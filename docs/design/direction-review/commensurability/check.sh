#!/usr/bin/env bash
# Rebuild only this argument and its local Lean dependencies from source.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../../formal"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/commensurability.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$tmp/Dao/Core"
export LEAN_NUM_THREADS=1 LEAN_PATH="$tmp"
compile() {
  local folder="$1" name
  shift
  for name in "$@"; do
    lean -j1 -DwarningAsError=true -R "$folder" -o "$tmp/$name.olean" "$folder/$name.lean"
  done
}
compile "$PWD" Dao/Core/{Meta,Arithmetic,Unfolding,Observation,Persistence,Composition}
compile "$here/.." ProofAudit
compile "$here" Trade Agreement Price Signal Check
