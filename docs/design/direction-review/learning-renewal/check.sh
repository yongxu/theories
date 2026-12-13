#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../../formal"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learning-renewal.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
export LEAN_PATH="$tmp" LEAN_NUM_THREADS=1
python3 -B -O "$here/check.py" "$tmp/Receipts.lean"
for m in Ledger Support OtherUse Linked Changing Price Battery Receipts; do
  src=$here
  if [[ "$m" == Price ]]; then src=../empirical/synthetic/paid-concepts; fi
  if [[ "$m" == Receipts ]]; then src=$tmp; fi
  lean -j1 -DwarningAsError=true -R "$src" -o "$tmp/$m.olean" "$src/$m.lean" | tee "$tmp/$m.log"
  if grep -F 'depends on axioms:' "$tmp/$m.log" | grep -Ev '\[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$'; then
    exit 1
  fi
  if [[ "$m" != Receipts && "$m" != Price ]]; then
    expected=3
    if [[ "$m" == Battery || "$m" == OtherUse ]]; then expected=4; fi
    test "$(grep -cE '(does not depend on any axioms|depends on axioms:)' "$tmp/$m.log")" = "$expected"
  fi
done
echo 'Checked 20 declarations, 7 price comparisons and 5 transfer checks.'
