#!/usr/bin/env bash
# Check timing and exposure, then compare fixed and adaptive offer tests.
set -euo pipefail
case "$*" in
  ""|--repeat) ;;
  *) echo "usage: bash check.sh [--repeat]" >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
source_tree="$root/docs/design/direction-review/shared-reserve"
tmp=$(mktemp -d)
trap 'rm -r -- "$tmp"' EXIT
cd "$root"
dir=empirical/synthetic/shared-relearning
for f in PLAN.zh.md walk.py assess.py; do
  rev=bd713e42ad
  if [[ $f = PLAN.zh.md ]]; then rev=1e6261032a; fi
  git show "$rev:$dir/timing/$f" | cmp - "$here/$f"
done
for f in pair.py score.py charges.tsv pairs.tsv; do
  git show "f903280a88:$dir/$f" | cmp - "$here/../$f"
done
git show "ff0bfa0221:empirical/synthetic/paid-concepts/run.py" | cmp - "$here/../../paid-concepts/run.py"
python3 -B "$here/assess.py" "$here" > "$tmp/score.json"
cmp "$here/score.json" "$tmp/score.json"
if [[ "$*" = --repeat ]]; then
  python3 -B "$here/walk.py" "$tmp/again"
  for f in paid.jsonl reference.tsv; do cmp "$here/$f" "$tmp/again/$f"; done
fi
python3 -B "$source_tree/replay.py" > "$tmp/prefix.log"
python3 -B "$here/certify.py" "$tmp/Books.lean"
python3 -B "$source_tree/refusal.py" > "$tmp/decisions.txt"
python3 -B "$here/decisions.py" "$tmp/decisions.txt" > "$tmp/Decisions.lean"
cd "$root/formal"
export LEAN_PATH="$tmp" LEAN_NUM_THREADS=1
mkdir -p "$tmp/Dao/Core"
for m in Meta Arithmetic Unfolding Observation; do
  lean -j1 -R . -o "$tmp/Dao/Core/$m.olean" "Dao/Core/$m.lean"
done
for m in Price Settlement Prefix Peak Books Choice Decisions; do
  case "$m" in
    Price|Settlement) base="$here/../../paid-concepts" ;;
    Prefix) base="$source_tree" ;;
    Peak|Choice) base="$here" ;;
    Books|Decisions) base="$tmp" ;;
  esac
  lean -j1 -DwarningAsError=true -R "$base" -o "$tmp/$m.olean" "$base/$m.lean" > "$tmp/$m.log" ||
    { cat "$tmp/$m.log" >&2; exit 1; }
done
python3 -B - "$tmp" "$here/score.json" <<'PY'
import json,re,sys
from pathlib import Path
logs,score=map(Path,sys.argv[1:])
record=json.loads(score.read_text())
settled=record["settled"]
expect={"SharedReserve."+n for n in ("upper","necessary","exactPrefix")}
expect.update("PaidConcepts.Peak."+n for n in ("lower","raise","sharp","blocked"))
expect.update("post"+s for s in record["blocked_on_reference"])
expect.update("pre"+str(s) for s in range(1262301,1262333) if s not in (1262324,1262327))
expect.update(key+str(s) for s in settled for key in ("ready","limit","combined"))
seen=set()
expect.update("PaidConcepts.Offer."+n for n in ("obstruction","sameRule","forced","voteIff","recordIff","sameLosses"))
expect.update(("byResponse","inParallel","noFixedPair","decisive","anyRecord","sameReport","fiveLost"))
for m in ("Prefix","Peak","Books","Choice","Decisions"):
    for line in (logs/(m+".log")).read_text().splitlines():
        match=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])",line)
        if not match or match[1] in seen:
            raise ValueError(line)
        if match[2] and set(match[2].split(", ")) - {"propext","Quot.sound","Classical.choice"}:
            raise ValueError(line)
        seen.add(match[1])
if seen!=expect or len(seen)!=94:
    raise ValueError(("receipts",seen^expect))
print("PC2 timing: replayed 32 pairs, checked 81 timing and 13 offer declarations.")
PY
