#!/usr/bin/env bash
# Focused check. No checkout files, shared build products or public entries are edited.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../../formal"
out=$(mktemp -d "${TMPDIR:-/tmp}/learning-seed.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out" LEAN_NUM_THREADS=1 LC_ALL=C

compile() {
  local src=$1 name=$2
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$name.olean" "$src/$name.lean" > "$out/$name.log" 2>&1 ||
    { cat "$out/$name.log" >&2; return 1; }
}

# The bridges and ReturnMap depend on the formal checkout. Reuse matching builds
# if available. Reconstruct just this dependency closure when missing or stale.
core=(Meta Arithmetic Unfolding Observation Persistence Composition Openness Boundaries
      SituationOperator SurgicalIntervention ScaleUnit AttentionAndCompression
      CausalCompression Continuation LocalDependence)
cache="$PWD/.lake/build/lib/lean"
fresh=true
for module in "${core[@]}"; do
  name="Dao/Core/$module"
  if [[ ! -s "$cache/$name.olean" || "$name.lean" -nt "$cache/$name.olean" ]]; then fresh=false; fi
done
if [[ "$fresh" == true && "${SEED_SOURCE_CORE:-0}" != 1 ]]; then
  export LEAN_PATH="$out:$cache"
else
  mkdir -p "$out/Dao/Core"
  for module in "${core[@]}"; do compile "$PWD" "Dao/Core/$module"; done
fi
compile "$here/../learning-renewal" TwoReadings
compile "$here/.." ReturnMap

names=(SeedWords SeedDepth SeedCapacity SeedLearner SeedLimit SeedPractice SeedBridge
       SeedOpportunity SeedBacking SeedOffer SeedHandoff SeedStream SeedSession SeedOnline
       SeedIndex SeedWiring SeedProduct SeedChoice SeedSafeTest SeedLoss SeedEvidence
       SeedGenerations SeedInfluence SeedCoupling SeedLineage
       SeedAlternatives SeedPolicy SeedThree
       SeedInterval SeedSwitch SeedRebuild SeedMisread SeedDelay SeedTight SeedRetain
       SeedScale SeedExtension SeedRing)
for module in "${names[@]}"; do
  compile "$here" "$module"
  echo "import $module" >> "$out/Audit.lean"
done
printf '%s\n' "${names[@]}" | sort > "$out/checked"
for src in "$here"/Seed*.lean; do basename "$src" .lean; done | sort > "$out/present"
diff -u "$out/present" "$out/checked"

# Each public theorem in the source files gets its own transitive axiom report.
# The TwoReadings import has a separate report for its own earlier declarations.
awk '
  /^namespace / {space[++level] = $2; next}
  /^end / {level--; next}
  /^theorem / {
    prefix = ""
    for (i=1; i<=level; i++) prefix = prefix space[i] "."
    print prefix $2
  }
  END {if (level != 0) exit 2}
' "$here"/Seed*.lean | sort > "$out/public"
sed 's/^/#print axioms /' "$out/public" >> "$out/Audit.lean"
lean -j1 -DwarningAsError=true -R "$out" "$out/Audit.lean" > "$out/audit.log" 2>&1 ||
  { cat "$out/audit.log" >&2; exit 1; }
if grep -F 'depends on axioms:' "$out/audit.log"; then exit 1; fi
sed -nE "s/^'([^']+)' does not depend on any axioms$/\1/p" "$out/audit.log" | sort > "$out/zero"
diff -u "$out/public" "$out/zero"
test -s "$out/zero"
echo "Checked ${#names[@]} modules and $(awk 'END {print NR}' "$out/zero") explicit public theorem declarations with no axiom dependencies."
lean -j1 -DwarningAsError=true --run "$here/Walkthrough.lean"
