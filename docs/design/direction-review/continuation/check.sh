#!/usr/bin/env bash
# Compile only the transitive sources of this argument, with an empty project cache.
set -euo pipefail
if (( $# > 1 )); then
  echo "Usage: bash check.sh [path/to/formal/.lake/packages]" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
base=$(cd "$here/.." && pwd)
if (( $# == 1 )); then packages=$(cd "$1" && pwd); fi
cd "$base/../../../formal"
packages=${packages:-"$PWD/.lake/packages"}
if [[ ! -d "$packages/mathlib/.lake/build/lib/lean/Mathlib" ]]; then
  echo "Supply the compiled formal/.lake/packages for this toolchain." >&2
  exit 2
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/continuation.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$tmp/Dao/Core"
export LEAN_NUM_THREADS=1 LEAN_PATH="$tmp"
for dir in "$packages"/*/.lake/build/lib/lean; do
  if [[ -d "$dir" ]]; then LEAN_PATH="$LEAN_PATH:$dir"; fi
done
compile() {
  local folder="$1" name
  shift
  for name in "$@"; do
    lean -j1 -DwarningAsError=true -R "$folder" -o "$tmp/$name.olean" "$folder/$name.lean"
  done
}
compile "$PWD" Dao/Core/{Meta,Arithmetic,Unfolding,Observation}
compile "$base" ProofAudit
compile "$base/formation-of-concern" Choice
compile "$base/transfer-lean" EvidenceClosure Coverage SignedChoices ConcernTransfer ChoiceTests
compile "$base/causal-order" OrderBasis
compile "$base/causal-order/formation" FiniteChoice Assembly Network Wiring Catalogue OpenInputs \
  Transfer WiringIdentity FinitePart Splicing Substitution FiniteRange Material Novelty FirstLoss \
  Locality BranchAssignment SharedOrigin FirstUse Offers Requirements Reuse SharedSubstitution \
  TreeDiagram UniformTests
compile "$base/formed-dependence" Contact
compile "$base/formed-dependence/composites" Catalysis Two Build Record Scan Distinctions \
  Relay Follow Interference Shortcut Cage Models
compile "$base/learning-renewal" Combine
compile "$base/joint-redirection" JointDecision
compile "$here" ChoiceAndUse SharedUse LiveCalls LocalDecision Check
