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
printf 'import Lean\nimport ReturnMap\n' > "$out/Audit.lean"
for module in "${names[@]}"; do
  compile "$here" "$module"
  echo "import $module" >> "$out/Audit.lean"
done
printf '%s\n' "${names[@]}" | sort > "$out/checked"
for src in "$here"/Seed*.lean; do basename "$src" .lean; done | sort > "$out/present"
diff -u "$out/present" "$out/checked"

# Ask Lean which named public theorems the compiled modules actually contain.
# Reject locally introduced axioms too. The old port uses a separate toolchain.
{
  echo 'open Lean'
  echo 'run_cmd do'
  printf '  let requested : Array Name := #['
  printf '`%s,' ReturnMap "${names[@]}"
  echo ']'
  cat <<'LEAN'
  let env ← getEnv
  let mut count := 0
  let mut generated := 0
  for m in requested do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Module missing {m}"
    let before := count
    for decl in env.header.moduleData[idx]!.constants do
      if let .axiomInfo _ := decl then
        throwError "Axiom in {m} {decl.name}"
      if let .thmInfo _ := decl then
        unless decl.name.isInternal || isPrivateName decl.name do
          let deps ← collectAxioms decl.name
          if (← findDeclarationRangesCore? decl.name).isSome then
            unless deps.isEmpty do throwError "{decl.name} depends on {deps}"
            count := count + 1
          else
            -- Lean also emits e.g. constructor injEq and congr_simp.
            for dep in deps do
              unless [`propext, `Quot.sound].contains dep do
                throwError "Unexpected dependency {dep} in {decl.name}"
            unless deps.isEmpty do generated := generated + 1
    if count == before then throwError "No public theorems checked in {m}"
  IO.println s!"{requested.size} modules, {count} public theorems with source ranges, no axioms."
  IO.println s!"{generated} generated theorems without source ranges use propext or Quot.sound."
LEAN
} >> "$out/Audit.lean"
lean -j1 -DwarningAsError=true -R "$out" "$out/Audit.lean"
lean -j1 -DwarningAsError=true --run "$here/Walkthrough.lean"
