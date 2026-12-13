#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../../formal"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learning-renewal.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
export LEAN_PATH="$tmp" LEAN_NUM_THREADS=1
python3 -B -O "$here/check.py" "$tmp/Receipts.lean"
for m in Ledger Support Linked Changing Receipts; do
  src=$here
  if [[ "$m" == Receipts ]]; then src=$tmp; fi
  lean -j1 -DwarningAsError=true -R "$src" -o "$tmp/$m.olean" "$src/$m.lean" | tee "$tmp/$m.log"
  if grep -F 'depends on axioms:' "$tmp/$m.log" | grep -Ev '\[(propext|Quot\.sound)(, (propext|Quot\.sound))*\]$'; then
    exit 1
  fi
  if [[ "$m" != Receipts ]]; then
    test "$(grep -cE '(does not depend on any axioms|depends on axioms:)' "$tmp/$m.log")" = 3
  fi
done
echo 'Checked 12 declarations and 6 generated price comparisons.'
