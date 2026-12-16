#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$src/../../../.." && pwd)
cd "$repo/formal"
dir=$(mktemp -d "${TMPDIR:-/tmp}/effect-proof.XXXXXXXX")
trap 'rm -r -- "$dir"' EXIT
export LEAN_PATH="$dir" LEAN_NUM_THREADS=1
compile() {
  lean -j1 -DwarningAsError=true -R "$1" -o "$dir/$2.olean" "$1/$2.lean"
}
mkdir -p "$dir/Dao/Core"
for m in Meta Arithmetic Unfolding Observation Persistence Composition Openness \
    Boundaries SituationOperator SurgicalIntervention ScaleUnit AttentionAndCompression \
    CausalCompression Continuation; do
  compile "$PWD" "Dao/Core/$m"
done
old=51a1415c6735e7d335ae750331a5ea5ef3d6c4eb:experiments/integrated-correction/general-framework/generative-basis/lean
for m in GenerativeCore inquiry-root/sufficiency/InquirySufficiency universal-ethics/OrganizationalRuleInheritance universal-ethics/JointPracticeContinuation; do
  git -c core.fsmonitor=false show "$old/$m.lean" > "$dir/${m##*/}.lean"
  compile "$dir" "${m##*/}"
done
reading="$repo/docs/design/direction-review/learning-renewal"
compile "$reading" TwoReadings
compile "$reading" Admission
count=0
for m in ChangingEffects EffectLevels Translation EffectsInUse Contact Scope \
    SharedFormation Turn Departure Reversal; do
  compile "$src" "$m" | tee "$dir/$m.log"
  expected=$(grep -c '^#print axioms ' "$src/$m.lean")
  actual=$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$dir/$m.log")
  if [[ "$actual" != "$expected" ]] || grep -F 'depends on axioms:' "$dir/$m.log" |
      grep -Ev '\[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$'; then
    echo "Unexpected axiom report in $m" >&2
    exit 1
  fi
  count=$((count + actual))
done
echo "Verified $count local axiom reports."
