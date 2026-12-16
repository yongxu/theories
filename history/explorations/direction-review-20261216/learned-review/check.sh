#!/usr/bin/env bash
# Optional argument: a trusted local build with matching sources beside its oleans.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
# --adjustment FORMAL also replays the real-valued calibration using a
# checkout with the locked Mathlib already built. Never fetch packages here.
formal=
if [[ "${1:-}" == --adjustment ]]; then
  formal=$(cd "$2" && pwd)
  shift 2
fi
reuse=
if [[ $# -gt 1 ]]; then exit 2; fi
if [[ $# -eq 1 ]]; then reuse=$(cd "$1" && pwd); fi
cd "$here/../../../../formal"
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
export LEAN_NUM_THREADS=1 LEAN_PATH="$out"
archive=archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean
module() {
  local name=$1 src=$2
  mkdir -p "$out/$(dirname "$name")"
  if [[ "$src" == archive/* ]]; then
    git show "$src.lean" > "$out/$name.lean"
  else
    cp "$src.lean" "$out/$name.lean"
  fi
  if [[ -n "$reuse" ]]; then
    cmp "$out/$name.lean" "$reuse/$name.lean"
    cp "$reuse/$name.olean" "$out/$name.olean"
  else
    lean -j1 -R "$out" -o "$out/$name.olean" "$out/$name.lean"
  fi
}
module EncounterEntry "$archive/encounter-entry/EncounterEntry"
module GenerativeCore "$archive/GenerativeCore"
for m in Prelude CoreHelpers Kernel/Modal Kernel/FiniteCounting Kernel/Diagonal Kernel/DissipativeOpen Kernel/Enriched; do
  module "Becoming/$m" "$archive/becoming/Becoming/$m"
done
for m in OpenAnalogyRu DiachronicDrift CoLexicalization; do
  module "LivingLanguageDynamics/$m" "$archive/living-language-dynamics/LivingLanguageDynamics/$m"
done
for m in Meta Arithmetic Unfolding Observation; do
  module "Dao/Core/$m" "Dao/Core/$m"
done
for m in EntryRecord PendingEntry BeforeDelivery AfterLoss ProtectAfterLoss JointTrigger Diagnosis; do
  module "$m" "$here/../$m"
done
check_local() {
  local name=$1 count=$2
  lean -j1 -DwarningAsError=true -R "$here" -o "$out/$name.olean" "$here/$name.lean" | tee "$out/log"
  awk '/^theorem / { print $2 }' "$here/$name.lean" | sort > "$out/expected"
  sed -nE "s/^'${name}\.([a-zA-Z]+)' (does not depend on any axioms|depends on axioms: \\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\\])$/\\1/p" "$out/log" | sort > "$out/actual"
  diff -u "$out/expected" "$out/actual"
  test "$(wc -l < "$out/log")" -eq "$count"
}
check_local LearnedReview 19
if [[ -n "$formal" ]]; then
  module InquirySufficiency "$archive/inquiry-root/sufficiency/InquirySufficiency"
  check_local GeneralInquiry 6
  for m in Price Settlement; do
    lean -j1 -DwarningAsError=true -R ../empirical/synthetic/paid-concepts \
      -o "$out/$m.olean" "../empirical/synthetic/paid-concepts/$m.lean"
  done
  check_local BeforePayment 8
  cmp lean-toolchain "$formal/lean-toolchain"
  cmp lake-manifest.json "$formal/lake-manifest.json"
  test -f "$formal/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean"
  for path in "$formal"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$path"
  done
  for m in SituatedTracking ActionAwareTracking DiagnosticTracking; do
    module "$m" "$archive/systems-complexity/analysis/$m"
  done
  check_local MeasuredAdjustment 16
  check_local CorrectionRange 11
fi
