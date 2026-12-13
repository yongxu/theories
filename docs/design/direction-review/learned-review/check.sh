#!/usr/bin/env bash
# Optional argument: a trusted local build with matching sources beside its oleans.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
reuse=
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
lean -j1 -DwarningAsError=true -R "$here" "$here/LearnedReview.lean" | tee "$out/log"
awk '/^theorem / { print $2 }' "$here/LearnedReview.lean" | sort > "$out/expected"
sed -nE "s/^'LearnedReview\.([a-zA-Z]+)' (does not depend on any axioms|depends on axioms: \\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\\])$/\\1/p" "$out/log" | sort > "$out/actual"
diff -u "$out/expected" "$out/actual"
test "$(wc -l < "$out/log")" -eq 19
