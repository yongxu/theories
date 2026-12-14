#!/usr/bin/env bash
# Rebuild only the historical sources actually imported by the roster test.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../../formal"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/rework.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
archive=51a1415c6735e7d335ae750331a5ea5ef3d6c4eb:experiments/integrated-correction/general-framework/generative-basis/lean
export LEAN_PATH="$tmp:$PWD/.lake/build/lib/lean" LEAN_NUM_THREADS=1

compile_module() {
  local dir=$1 name=$2
  lean -j1 -DwarningAsError=true -R "$dir" -o "$tmp/$name.olean" "$dir/$name.lean" |
    tee "$tmp/$name.log"
}

for path in GenerativeCore universal-ethics/OrganizationalRuleInheritance universal-ethics/JointPracticeContinuation; do
  name=${path##*/}
  git show "$archive/$path.lean" > "$tmp/$name.lean"
  compile_module "$tmp" "$name"
done
compile_module "$here/../learning-renewal" AdmissionReach

for name in BrakeReview CandidateReport RosterRevoke; do
  compile_module "$here" "$name"
  awk '/^theorem / {print $2}' "$here/$name.lean" | sort > "$tmp/expected"
  test -s "$tmp/expected"
  sed -nE "s/^'${name}\.([a-zA-Z0-9_]+)' does not depend on any axioms$/\1/p" "$tmp/$name.log" > "$tmp/actual"
  if [[ "$name" == RosterRevoke ]]; then
    sed -nE "s/^'${name}\.([a-zA-Z0-9_]+)' depends on axioms: \[(propext|Quot\.sound)(, (propext|Quot\.sound))*\]$/\1/p" "$tmp/$name.log" >> "$tmp/actual"
  fi
  sort "$tmp/actual" > "$tmp/sorted"
  diff -u "$tmp/expected" "$tmp/sorted"
done
