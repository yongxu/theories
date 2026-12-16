#!/usr/bin/env bash
# Called with a fresh output directory. Reuse the existing Observation build.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(cd "$1" && pwd)
cd "$here/../../../../formal"
export LEAN_NUM_THREADS=1
./lakew build Dao.Core.Observation
./lakew env printenv LEAN_PATH > "$out/path"
export LEAN_PATH="$out:$(cat "$out/path")"
archive=archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean
dependency() {
  local name=$1 source=$2
  case "$source" in
    archive/*) git show "$source.lean" > "$out/$name.lean" ;;
    *) cp "$source.lean" "$out/$name.lean" ;;
  esac
  lean -j1 -R "$out" -o "$out/$name.olean" "$out/$name.lean" > "$out/$name.log" ||
    { cat "$out/$name.log" >&2; exit 1; }
}
dependency GenerativeCore "$archive/GenerativeCore"
dependency InquirySufficiency "$archive/inquiry-root/sufficiency/InquirySufficiency"
dependency EncounterEntry "$archive/encounter-entry/EncounterEntry"
dependency GeneralInquiry "$here/../learned-review/GeneralInquiry"
dependency Inquiry "$here/../inquiry-inheritance/Inquiry"
dependency Meeting "$here/../flourishing/Meeting"
dependency Outing "$here/../flourishing/Outing"
dependency Deadline "$here/../flourishing/Deadline"
dependency Selection "$here/../flourishing/Selection"
dependency Witness "$here/../flourishing/Witness"
