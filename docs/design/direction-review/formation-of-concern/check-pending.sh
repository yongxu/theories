#!/usr/bin/env bash
# A prepared path must contain the matching Joint modules and their dependencies.
# Use --joint only when rebuilding the joint research chain is already warranted.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
case "${1-}" in
  --joint)
    # Keep the upstream private build alive for the additional check.
    exec bash -c 'source "$0"; bash "$1" --prepared' \
      "$here/../joint-redirection/check.sh" "$here/check-pending.sh" ;;
  --prepared|--audit)
    : "${LEAN_PATH:?Point LEAN_PATH at the current compiled research modules}" ;;
  *)
    echo "Usage: $0 --prepared | --audit | --joint" >&2
    exit 2 ;;
esac
cd "$here"
export LEAN_NUM_THREADS=1
ELAN_TOOLCHAIN=$(cat ../../../../formal/lean-toolchain)
export ELAN_TOOLCHAIN
dest=$(mktemp -d "${TMPDIR:-/tmp}/pending.XXXXXXXX")
trap 'rm -r -- "$dest"' EXIT
export LEAN_PATH="$dest:$LEAN_PATH"
if [[ $1 == --prepared ]]; then
  for file in UnfinishedWork SameSuccessfulPast CostOfWaiting TwoObservedChoices \
              ActionOrOutcome LifetimeNotice LastChance; do
    lean -j1 -DwarningAsError=true -o "$dest/$file.olean" "$file.lean"
  done
fi
lean -j1 -DwarningAsError=true CheckPending.lean
python3 -B check_pending.py
