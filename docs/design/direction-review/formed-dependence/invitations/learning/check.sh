#!/usr/bin/env bash
# Recheck the saved decisions, optionally repeat the original two runs in scratch space.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
pyrun() {
  uv run --offline --no-project --python 3.11.2 --with torch==2.11.0 --with numpy==2.4.6 python -B "$@"
}
case "${1-}" in
  '') ;;
  --refit)
    work=$(mktemp -d "${TMPDIR:-/tmp}/invitation-weights.XXXXXXXX")
    trap 'rm -r -- "$work"' EXIT
    pyrun learn.py --output "$work/first"
    for f in results.json decisions.json.gz weights.json.gz; do
      cmp "first/$f" "$work/first/$f"
    done
    pyrun extension.py --output "$work/second"
    for f in results.json decisions.json.gz; do
      cmp "second/$f" "$work/second/$f"
    done
    echo "Reproduced all five archives byte for byte."
    ;;
  *) echo 'usage: bash check.sh [--refit]' >&2; exit 2 ;;
esac
pyrun verify.py
pyrun endpoint.py
