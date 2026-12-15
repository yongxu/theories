#!/usr/bin/env bash
# Compile only this lane and the common proof auditor.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../../formal"
work=$(mktemp -d "${TMPDIR:-/tmp}/music.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
export LEAN_NUM_THREADS=1
paths=$(./lakew env printenv LEAN_PATH)
export LEAN_PATH="$work:$paths"
compile_music_module() {
  lean -j1 -DwarningAsError=true -R "$1" -o "$work/$2.olean" "$1/$2.lean"
}
compile_music_module "$here/.." ProofAudit
compile_music_module "$here" Resonance
compile_music_module "$here" AfterSound
compile_music_module "$here" Pairing
compile_music_module "$here" ShortNote
compile_music_module "$here" Check
