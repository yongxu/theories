#!/usr/bin/env bash
set -euo pipefail
case "$*" in ""|--audit) ;; *) echo 'usage: bash check.sh [--audit]' >&2; exit 2;; esac
cd "$(dirname "$0")"
rel=$(git rev-parse --show-prefix)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
runner="${PYTHON:-python3}"
for file in PLAN.zh.md wire.py pool.py induce.py study.py judge.py test_pool.py; do
    git show "7f04356e20fe014a3d846a46c93eaf0d269e56bf:$rel$file" | cmp - "$file"
done
for file in ledger.jsonl.gz score.json; do
    git show "aed9f6b930c4b6897620d5fef101a540e6f3c16b:$rel$file" | cmp - "$file"
done
"$runner" -B -m unittest test_pool
"$runner" -B judge.py ledger.jsonl.gz | cmp - score.json
if [[ "$*" = --audit ]]; then
    "$runner" -B replay.py
fi
echo "Alignment cases and score matched"
