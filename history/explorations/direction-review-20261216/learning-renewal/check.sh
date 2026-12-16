#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../../formal"
if (( $# > 1 )) || [[ $# == 1 && "$1" != --choice && "$1" != --reference && "$1" != --readings ]]; then
  echo "usage: bash check.sh [--choice | --reference | --readings]" >&2
  exit 2
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learning-renewal.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
export LEAN_PATH="$tmp" LEAN_NUM_THREADS=1

compile_module() {
  local src=$1 m=$2
  lean -j1 -DwarningAsError=true -R "$src" -o "$tmp/$m.olean" "$src/$m.lean" | tee "$tmp/$m.log"
  if grep -F 'depends on axioms:' "$tmp/$m.log" | grep -Ev '\[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$'; then
    exit 1
  fi
}

if [[ ${1:-} != --readings ]]; then
  python3 -B -O "$here/check.py" "$tmp/Receipts.lean"
  for m in Ledger Support OtherUse Linked Changing Price Battery Receipts; do
    src=$here
    if [[ "$m" == Price ]]; then src=../empirical/synthetic/paid-concepts; fi
    if [[ "$m" == Receipts ]]; then src=$tmp; fi
    compile_module "$src" "$m"
    if [[ "$m" != Receipts && "$m" != Price ]]; then
      expected=3
      if [[ "$m" == Battery || "$m" == OtherUse ]]; then expected=4; fi
      test "$(grep -cE '(does not depend on any axioms|depends on axioms:)' "$tmp/$m.log")" = "$expected"
    fi
  done
  echo 'Checked 20 declarations, 7 price comparisons and 5 transfer checks.'
fi
if [[ $# == 0 ]]; then exit 0; fi

# The optional comparison imports the historical episode and the current
# mathematical core. Keep the original replay independent of git and Mathlib.
archive=51a1415c6735e7d335ae750331a5ea5ef3d6c4eb:experiments/integrated-correction/general-framework/generative-basis/lean
sources=(GenerativeCore inquiry-root/sufficiency/InquirySufficiency)
if [[ $1 != --readings ]]; then
  sources+=(inquiry-root/KnowledgeCorrespondence
    universal-ethics/generative-capacity/{PracticalJudgment,GoalFormationRevision})
else
  sources+=(universal-ethics/{OrganizationalRuleInheritance,JointPracticeContinuation})
fi
for name in "${sources[@]}"; do
  git show "$archive/$name.lean" > "$tmp/${name##*/}.lean"
  compile_module "$tmp" "${name##*/}"
done
mkdir -p "$tmp/Dao/Core"
for m in Meta Arithmetic Unfolding Observation Persistence Composition; do
  compile_module "$PWD" "Dao/Core/$m"
done
compile_module "$here/../learned-review" GeneralInquiry
modules=(LaterChoice RecordUse SecondUse LearnedChoice Timing)
if [[ $1 == --reference ]]; then
  for m in CompositionalAcquisition CompositionalFormation CompositionalTransmission \
           AcquiredSegmentation AcquiredBinding; do
    git show "$archive/inquiry-root/$m.lean" > "$tmp/$m.lean"
    compile_module "$tmp" "$m"
  done
  modules+=(Reference Receipt Reconsider ReturnSignal NextTrial)
fi
if [[ $1 == --reference || $1 == --readings ]]; then
  for m in Openness Boundaries SituationOperator SurgicalIntervention ScaleUnit \
           AttentionAndCompression CausalCompression Continuation; do
    compile_module "$PWD" "Dao/Core/$m"
  done
fi
for built in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$built" ]]; then export LEAN_PATH="$LEAN_PATH:$built"; fi
done

if [[ $1 == --readings ]]; then
  # Rebuild the language and prediction dependencies used by LearnedWords.
  mkdir -p "$tmp"/{Becoming/Kernel,LivingLanguageDynamics,Dao/Analysis}
  for m in Becoming/{Prelude,CoreHelpers,Kernel/{Modal,FiniteCounting,Diagonal,DissipativeOpen,Enriched}}; do
    git show "$archive/becoming/$m.lean" > "$tmp/$m.lean"
    compile_module "$tmp" "$m"
  done
  for m in LivingLanguageDynamics/{OpenAnalogyRu,DiachronicDrift,CoLexicalization}; do
    git show "$archive/living-language-dynamics/$m.lean" > "$tmp/$m.lean"
    compile_module "$tmp" "$m"
  done
  for m in Probability ActionValue; do compile_module "$PWD" "Dao/Analysis/$m"; done
  for m in InformationGap DecisionSufficiency; do compile_module "$here/.." "$m"; done
  compile_module "$here/../learned-review" LearnedWords
  modules=(LaterChoice Reference TwoReadings Admission AdmissionReach ShortContext LearnedUse)
fi

count=0
for m in "${modules[@]}"; do
  compile_module "$here" "$m"
  awk '/^theorem / {print $2}' "$here/$m.lean" | sort > "$tmp/expected"
  sed -nE "s/^'${m}\.([a-zA-Z0-9_]+)' (does not depend on any axioms|depends on axioms: .*)$/\\1/p" \
    "$tmp/$m.log" | sort > "$tmp/actual"
  diff -u "$tmp/expected" "$tmp/actual"
  count=$((count + $(wc -l < "$tmp/actual")))
done
if [[ $1 == --readings ]]; then
  echo "Checked all $count public theorems in ${#modules[@]} modules."
else
  echo "Checked all $count public theorems on later choices."
fi
