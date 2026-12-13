#!/usr/bin/env bash
# Optional argument: trusted local directory with corresponding .lean and
# .olean files. Copy a dependency only after comparing its complete source.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
reuse=
if [[ $# -gt 1 ]]; then exit 2; fi
if [[ $# -eq 1 ]]; then reuse=$(cd "$1" && pwd); fi
cd "$here/../../../../formal"
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
mkdir -p "$out/Dao/Core"
export LEAN_PATH="$out" LEAN_NUM_THREADS=1
archive=archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean
dependency() {
  local name=$1 source=$2
  case "$source" in
    archive/*) git show "$source.lean" > "$out/$name.lean" ;;
    *) cp "$source.lean" "$out/$name.lean" ;;
  esac
  if [[ -n "$reuse" && -f "$reuse/$name.olean" ]]; then
    cmp "$out/$name.lean" "$reuse/$name.lean"
    cp "$reuse/$name.olean" "$out/$name.olean"
  else
    lean -j1 -R "$out" -o "$out/$name.olean" "$out/$name.lean" > "$out/dependency.log" ||
      { cat "$out/dependency.log" >&2; exit 1; }
  fi
}
for m in Meta Arithmetic Unfolding Observation; do
  dependency "Dao/Core/$m" "Dao/Core/$m"
done
dependency GenerativeCore "$archive/GenerativeCore"
dependency InquirySufficiency "$archive/inquiry-root/sufficiency/InquirySufficiency"
dependency EncounterEntry "$archive/encounter-entry/EncounterEntry"
dependency GeneralInquiry "$here/../learned-review/GeneralInquiry"
lean -j1 -DwarningAsError=true -R "$here" -o "$out/Inquiry.olean" "$here/Inquiry.lean" |
  tee "$out/check.log"
awk '/^theorem / { print $2 }' "$here/Inquiry.lean" | sort > "$out/declared"
sed -nE "s/^'Inquiry\.(Menu|Example)\.([a-zA-Z]+)' (does not depend on any axioms|depends on axioms: \[(propext|Quot\.sound)(, (propext|Quot\.sound))*\])$/\2/p" "$out/check.log" |
  sort > "$out/verified"
test -s "$out/declared"
diff -u "$out/declared" "$out/verified"
test "$(wc -l < "$out/check.log")" -eq "$(wc -l < "$out/declared")"
