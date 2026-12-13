#!/usr/bin/env bash
set -euo pipefail
case "$*" in ""|--audit) ;; *) echo 'usage: bash check.sh [--audit]' >&2; exit 2;; esac
cd "$(dirname "$0")"
rel=$(git rev-parse --show-prefix)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
runner="${PYTHON:-python3}"
# The old high-price branch is a paired control. Check its source as well.
bash ../alignment/check.sh
for file in PLAN.zh.md grade.py noisy.py reopen.py structure.py test_forms.py; do
    git show "d4334fd4bb7eb2f884ce6c34c248672e77d342b1:$rel$file" | cmp - "$file"
done
for file in ledger.jsonl.gz score.json; do
    git show "37e9537b2e0497d1bfe901bb50272f3498bdcc83:$rel$file" | cmp - "$file"
done
"$runner" -B -m unittest test_forms
"$runner" -B grade.py ledger.jsonl.gz | cmp - score.json
if [[ "$*" = --audit ]]; then
    "$runner" -B replay_forms.py
fi
echo "Local forms and high-price results matched"
