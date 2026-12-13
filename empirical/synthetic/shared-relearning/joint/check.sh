#!/usr/bin/env bash
set -euo pipefail
case "$*" in
  ""|--repeat) ;;
  *) echo 'usage: bash check.sh [--repeat]' >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
cd "$here"
p=empirical/synthetic/shared-relearning/joint
for f in PLAN.zh.md policy.py trial.py audit.py ledger.jsonl score.json; do
  case "$f" in
    PLAN.zh.md) rev=776cb0082b ;;
    ledger.jsonl|score.json) rev=dd71186e70 ;;
    *) rev=f8c8313eef ;;
  esac
  git show "$rev:$p/$f" | cmp - "$f"
done
for f in pair.py pairs.tsv timing/paid.jsonl timing/reference.tsv; do
  git show "0e86950616:empirical/synthetic/shared-relearning/$f" | cmp - "../$f"
done
python3 -B -O audit.py ledger.jsonl >"$work/score.json"
cmp "$work/score.json" score.json
python3 -B -O review.py
python3 -B -O reconstruct.py
if [[ "$*" = --repeat ]]; then
  python3 -B -O trial.py "$work/replayed"
  cmp "$work/replayed" ledger.jsonl
fi
python3 -B -O export.py ledger.jsonl >"$work/Accounts.lean"

cd "$root/formal"
export LEAN_PATH="$work" LEAN_NUM_THREADS=1 WEN_BRIDGES_REPORT_DIR="$work/reports"
mkdir -p "$work/Dao/Core" "$work/WenBridges/Export" "$work/reports"
for m in Meta Arithmetic Unfolding Observation Persistence JointKernel Openness Composition Boundaries SituationOperator ScaleUnit; do
  lean -j1 -R . -o "$work/Dao/Core/$m.olean" "Dao/Core/$m.lean"
done
build_module() {
  local base=$1 name=$2
  lean -j1 -DwarningAsError=true -R "$base" -o "$work/$name.olean" "$base/$name.lean" \
    > "$work/$name.log" 2>&1 || { cat "$work/$name.log" >&2; return 1; }
}
cp "$root/wen/bridges/export/NativeCorpus.lean" "$work/WenBridges/Export/"
cp "$root/wen/bridges/"{Common,ExactSummaryIffFibers}.lean "$work/WenBridges/"
for m in Export/NativeCorpus Common ExactSummaryIffFibers; do
  build_module "$work" "WenBridges/$m"
done
build_module "$here/../../paid-concepts" Price
build_module "$here" Handoff
build_module "$work" Accounts
python3 -B -O - "$work" <<'PY'
import re,sys
from pathlib import Path
work = Path(sys.argv[1])
want = {"PaidConcepts.Handoff." + name for name in
        ["paid","staysShort","possibleIff","boundaryIff","ofCertificate"]}
want.update(re.findall(r"^theorem (case\d+[LR]) ", (work/"Accounts.lean").read_text(), re.M))
seen = set()
for name in ("Handoff","Accounts"):
    for s in (work/(name + ".log")).read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])", s)
        if not m or m[1] in seen:
            raise ValueError(s)
        if m[2] and set(m[2].split(", ")) - {"propext","Quot.sound","Classical.choice"}:
            raise ValueError(s)
        seen.add(m[1])
if seen != want or len(seen) != 41:
    raise ValueError((len(seen), seen ^ want))
print("PC3: five general results and 36 priced handoffs, with Wen and Response dependencies.")
PY
