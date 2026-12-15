#!/usr/bin/env bash
# Compile only this lane and the common proof auditor.
set -euo pipefail
case ${1:-all} in
  all|--waves|--chain|--open|--variation) mode=${1:-all} ;;
  *) echo "Usage: $0 [--waves|--chain|--open|--variation]" >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../../formal"
work=$(mktemp -d "${TMPDIR:-/tmp}/music.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
export LEAN_NUM_THREADS=1
if [[ $mode == all || $mode == --variation ]]; then
  ./lakew build Dao.Core.Continuation
fi
paths=$(./lakew env printenv LEAN_PATH)
export LEAN_PATH="$work:$paths"
compile_music_module() {
  lean -j1 -DwarningAsError=true -R "$1" -o "$work/$2.olean" "$1/$2.lean"
}
compile_music_module "$here/.." ProofAudit
if [[ $mode == all || $mode == --variation ]]; then
  for module in Variation KeptIntervals VariationCheck; do
    compile_music_module "$here" "$module"
  done
fi
if [[ $mode == all || $mode == --waves ]]; then
  for module in Resonance AfterSound Pairing ShortNote Check; do
    compile_music_module "$here" "$module"
  done
fi
if [[ $mode == all || $mode == --chain || $mode == --open ]]; then
  compile_music_module "$here" ResonantChain
fi
if [[ $mode == all || $mode == --chain ]]; then
  for module in ChainLaunch Fading ReturnCost ClockReplay KeepOrRemove FiniteLifetime FirstRise ChainCheck; do
    compile_music_module "$here" "$module"
  done
fi
if [[ $mode == all || $mode == --open ]]; then
  for module in OpenBand OpenLaunch OpenRise OpenTime OpenCheck; do
    compile_music_module "$here" "$module"
  done
fi
