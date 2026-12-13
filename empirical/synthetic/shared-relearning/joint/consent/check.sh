#!/usr/bin/env bash
set -euo pipefail
case "$*" in
  ""|--repeat) ;;
  *) echo 'usage: bash check.sh [--repeat]' >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../.." && pwd)
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
cd "$here"
p=empirical/synthetic/shared-relearning/joint
for f in PLAN.zh.md orders.py judge_orders.py accounts.jsonl result.json; do
  case "$f" in
    PLAN.zh.md) rev=59dc64b424 ;;
    accounts.jsonl|result.json) rev=b97f870590 ;;
    *) rev=4179eb4d63 ;;
  esac
  git show "$rev:$p/consent/$f" | cmp - "$f"
done
for f in policy.py trial.py audit.py; do
  git show "f8c8313eef:$p/$f" | cmp - "../$f"
done
git show "678c9928ec:empirical/synthetic/shared-relearning/pair.py" | cmp - ../../pair.py
git show "ff0bfa0221:empirical/synthetic/paid-concepts/run.py" | cmp - ../../../paid-concepts/run.py
python3 -B -O judge_orders.py accounts.jsonl > "$work/result.json"
cmp "$work/result.json" result.json
python3 -B -O limits.py
if [[ "$*" = --repeat ]]; then
  python3 -B -O orders.py "$work/replayed"
  cmp "$work/replayed" accounts.jsonl
  echo "PC3-R: reproduced all 32 panels byte for byte."
fi
python3 -B -O limits.py --lean > "$work/Fees.lean"

cd "$root/formal"
export LEAN_PATH="$work" LEAN_NUM_THREADS=1
mkdir -p "$work/Dao/Core"
for m in Meta Arithmetic Unfolding Observation; do
  lean -j1 -R . -o "$work/Dao/Core/$m.olean" "Dao/Core/$m.lean"
done
build_module() {
  local base=$1 name=$2
  lean -j1 -DwarningAsError=true -R "$base" -o "$work/$name.olean" "$base/$name.lean" \
    > "$work/$name.log" 2>&1 || { cat "$work/$name.log" >&2; return 1; }
}
for m in Price Settlement CheckPrice; do
  build_module "$here/../../../paid-concepts" "$m"
done
build_module "$here" Expense
build_module "$work" Fees
python3 -B -O - "$work" <<'PY'
import re
import sys
from pathlib import Path

work = Path(sys.argv[1])
want = {"Consent." + name for name in ("limitIff", "askIff", "splitIff", "tableIff")}
want.update(("seatsIff", "rolesIff", "bySeedIff", "allRolesIff"))
want.update(re.findall(r"^theorem (cap\d+[LR][guv]) ", (work/"Fees.lean").read_text(), re.M))
seen = set()
for name in ("Expense", "Fees"):
    for s in (work/(name + ".log")).read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])", s)
        if not m or m[1] in seen:
            raise ValueError(s)
        if m[2] and set(m[2].split(", ")) - {"propext","Quot.sound","Classical.choice"}:
            raise ValueError(s)
        seen.add(m[1])
if seen != want or len(seen) != 122:
    raise ValueError((len(seen), seen ^ want))
print("PC3-R: four general results, 114 individual limits and four table limits.")
PY
