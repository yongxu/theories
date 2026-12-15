#!/usr/bin/env bash
# Compile only this lane and the common proof auditor.
set -euo pipefail
case ${1:-all} in
  all|--waves|--chain) mode=${1:-all} ;;
  *) echo "Usage: $0 [--waves|--chain]" >&2; exit 2 ;;
esac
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
if [[ $mode != --chain ]]; then
  for module in Resonance AfterSound Pairing ShortNote Check; do
    compile_music_module "$here" "$module"
  done
fi
if [[ $mode != --waves ]]; then
  for module in ResonantChain ChainLaunch Fading ReturnCost ClockReplay KeepOrRemove FiniteLifetime FirstRise ChainCheck; do
    compile_music_module "$here" "$module"
  done
fi
