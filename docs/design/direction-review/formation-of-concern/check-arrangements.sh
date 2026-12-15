#!/usr/bin/env bash
# Reuse the upstream one-thread build. No full Dao build required.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
case "${1-}" in
  --joint)
    (cd "$here/../../../../formal" && ./lakew build Mathlib.Dynamics.PeriodicPts.Lemmas Mathlib.GroupTheory.Perm.Support)
    exec bash -c 'source "$0"; ARRANGEMENTS_SAME_BUILD="$out" bash "$1" --prepared' \
      "$here/../joint-redirection/check.sh" "$here/check-arrangements.sh" ;;
  --prepared|--audit)
    : "${LEAN_PATH:?Provide the compiled shared modules, including AnActionAndItsRemainder}" ;;
  *)
    echo "Usage: bash check-arrangements.sh --prepared | --audit | --joint" >&2
    exit 2 ;;
esac
cd "$here"
export LEAN_NUM_THREADS=1
ELAN_TOOLCHAIN=$(cat ../../../../formal/lean-toolchain)
export ELAN_TOOLCHAIN
dest=$(mktemp -d "${TMPDIR:-/tmp}/arrangements.XXXXXXXX")
trap 'rm -r -- "$dest"' EXIT
export LEAN_PATH="$dest:$LEAN_PATH"
if [[ $1 == --prepared ]]; then
  for file in SkippingActions DuplicateProduction AfterTheSameHistory BeforeThePendingStep \
              OneChangeSuffices FromThisStart WhenClearingHelps \
              WhatReturns ReversibleBelow WhenBothReplay SamePastBelow \
              WhatAChoiceReveals TwoOrdersFromOneRecord \
              AskingAboutTheLaw WhenTheProbeMisleads EarlierOccurrence WhatTestingCosts; do
    # Only reuse a file just compiled by the parent joint run in its
    # private directory. An arbitrary older LEAN_PATH entry is not enough.
    if [[ -n ${ARRANGEMENTS_SAME_BUILD:-} && -f $ARRANGEMENTS_SAME_BUILD/$file.olean ]]; then
      continue
    fi
    lean -j1 -DwarningAsError=true -o "$dest/$file.olean" "$file.lean"
  done
fi
lean -j1 -DwarningAsError=true CheckArrangements.lean
python3 -B check_arrangements.py
python3 -B check_probe.py
python3 -B check_offers_again.py
python3 -B check_return.py
