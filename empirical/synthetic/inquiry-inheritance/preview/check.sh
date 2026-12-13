#!/usr/bin/env bash
set -euo pipefail
case "$*" in
    ""|--prices|--repeat) ;;
    *) echo "usage: bash check.sh [--prices|--repeat]" >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
python="${PYTHON:-python3}"
"$python" -B -O - <<'PY'
import sys
if sys.version_info[:2] != (3,14):
    raise SystemExit("Use PC3's Python 3.14 (set PYTHON to its executable)")
PY
for f in PLAN.zh.md preview.py score.py test_preview.py; do
    git show "7a1e097db731995ab758f580c511b2c73ce37a81:empirical/synthetic/inquiry-inheritance/preview/$f" | cmp - "$f"
done
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
"$python" -B -O test_preview.py
"$python" -B -O score.py ledger.jsonl > "$work/score.json"
cmp "$work/score.json" score.json
if [[ "$*" = --prices || "$*" = --repeat ]]; then
    "$python" -B -O check_prices.py ledger.jsonl
fi
if [[ "$*" = --repeat ]]; then
    "$python" -B -O preview.py "$work/ledger.jsonl"
    cmp "$work/ledger.jsonl" ledger.jsonl
fi
echo 'Prefix audit passed'
