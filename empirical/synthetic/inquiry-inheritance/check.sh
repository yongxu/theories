#!/usr/bin/env bash
# Read the committed receipts. Keep each experiment's imports in its own interpreter.
set -euo pipefail
case "$*" in
    ""|--audit) ;;
    *) echo 'usage: bash check.sh [--audit]' >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
repo=$(git rev-parse --show-toplevel)
rel=$(git rev-parse --show-prefix)
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
export PYTHON="${PYTHON:-python3}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
"$PYTHON" -B -c 'import sys,numpy; print(sys.version.split()[0], "NumPy", numpy.__version__,flush=True)'

# The full IDs bind the plans, engines, adjudicators and test files to their freezes.
for rev in d9f24ab9144b18e8f3aa51fbb1ef4b2ca9d6970b fb6c44b2889f5094a8c1ca45041b56911705b5fd \
           bffb30f2a7e35e2276f2ebc99212d49337157549 e6fd4f1dc41958cf2cbcc8a6b313d260f69f667e \
           c66b30f74158aff7d3aed3d71b72e28867f67b7d cb99db808b91dd6c736a968adee6505642a138c3 \
           a5834dfdd12c554db16eecacff65eab4a5433a5f 705613be75e496c9659c1c06814ba98bcd6a71f8 \
           99831f0415cca754799d4ca7e15146e1b2f4bf1b 23146ddb4f33ec7efa6e0901bfe9c8cfe26c1ada; do
    git -C "$repo" diff-tree --no-commit-id --name-only -r "$rev" -- "$rel" > "$work/paths"
    test -s "$work/paths"
    while IFS= read -r file; do
        git -C "$repo" show "$rev:$file" | cmp - "$repo/$file"
    done < "$work/paths"
    echo "Matched $rev"
done
bash preview/check.sh --prices

review() (
    cd "$1"
    echo "Scoring $1"
    scoring=$2
    shift 2
    "$PYTHON" -B -m unittest "$@"
    gzip -cd ledger.jsonl.gz > "$work/ledger.jsonl"
    "$PYTHON" -B "$scoring" "$work/ledger.jsonl" > "$work/score.json"
    cmp "$work/score.json" score.json
)
review . verdict.py test_lab test_heir
review room grade.py test_room
review questions decide.py test_policy test_dormant
review renewal assess.py test_listen
review feedback judge.py test_work
"$PYTHON" -B feedback/difference.py > "$work/difference.json"
cmp "$work/difference.json" feedback/difference.json
"$PYTHON" -B renewal/ceiling.py > "$work/ceiling.json"
cmp "$work/ceiling.json" renewal/ceiling.json
if [[ "$*" = --audit ]]; then
    for script in check_uses.py room/verify_room.py questions/verify_questions.py renewal/check.py feedback/replay.py; do
        echo "Replaying $script"
        "$PYTHON" -B "$script"
    done
fi
echo "All selected checks passed"
