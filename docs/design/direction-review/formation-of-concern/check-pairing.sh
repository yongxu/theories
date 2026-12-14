#!/bin/sh
# Compile the requested rounds in a fresh directory with the repository toolchain.
set -eu
consumer=
base="Choice Encounter Joint Evidence Collision Pairing Faces Control"
case "${1-}" in
  "") modules="$base RevisionCost Crossing Intervention Correction Access"
      checks="Check CheckPairing" ;;
  --use|--reopen|--feedback)
      modules="$base OldUse ReturnPath FirstReturn Attainment TransferTest Reordered BothReturns Strength SplitChannels UseTransfer"
      checks="CheckUse"
      if [ "$1" != --use ]; then
        modules="$modules EarlyPairs BusyWindow LocalMarks ContactSites Spent Protection Admission Lasting Origin OneReturn Exclusive Reopen"
        checks="$checks CheckReopen"
      fi
      if [ "$1" = --feedback ]; then
        modules="$modules Feedback Deadline Detours LocalReadout"
        checks="$checks CheckDeadline"
      fi
      case "${2-}" in
        "") ;;
        /*) consumer="$2" ;;
        *) consumer="$PWD/$2" ;;
      esac ;;
  *) echo "Usage: $0 [--use|--reopen|--feedback [consumer.lean]]" >&2; exit 2 ;;
esac
cd "$(dirname "$0")"
ELAN_TOOLCHAIN=$(cat ../../../../formal/lean-toolchain)
export ELAN_TOOLCHAIN
out=$(mktemp -d)
trap 'rm -f "$out"/*.olean "$out/axioms"; rmdir "$out"' EXIT
export LEAN_PATH="$out"
for name in $modules
do
  lean -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
for check in $checks
do
  lean -DwarningAsError=true "$check.lean" > "$out/axioms" || { cat "$out/axioms"; exit 1; }
  cat "$out/axioms"
  if grep -q 'sorryAx' "$out/axioms"; then exit 1; fi
done
if [ -n "$consumer" ]; then
  lean -DwarningAsError=true "$consumer"
fi
