#!/usr/bin/env bash
# Focused reproduction, including just the new slice of Dao.Test.Axioms.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base=$(dirname "$src")
cd "$src/../../../../formal"
out=$(mktemp -d "${TMPDIR:-/tmp}/common-reading.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
export LEAN_NUM_THREADS=1
./lakew build Dao.Core
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"

# Use the repository's zero-axiom policy for generated and private declarations too.
python3 - "$out/Focused.lean" <<'PY'
from pathlib import Path
import re
import sys

audit = Path("Dao/Test/Axioms.lean").read_text()
module = "Dao.Core.CommonReading"
guards = audit.split("-- `" + module + "`", 1)[1].split("\n", 1)[1].split("\n-- `", 1)[0]
names = re.findall(r"^theorem (\w+)", Path("Dao/Core/CommonReading.lean").read_text(), re.M)
if not names or names != re.findall(r"#print axioms Dao\.Core\.CommonReading\.(\w+)", guards):
    sys.exit("Core theorem list and guards disagree.")
policy = audit[audit.index("  let checkZeroAxiom ("):audit.index("  let checkStdAxioms (")]
Path(sys.argv[1]).write_text("import Lean\nimport Dao.Core\n" + guards + """
run_cmd do
  let env ← Lean.getEnv
  let mut total := 0
  let mut failures : Array String := #[]
""" + policy + """
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if modName == `Dao.Core.CommonReading then
      let ax ← Lean.collectAxioms n
      failures := checkZeroAxiom modName n ax failures
      total := total + 1
  if !failures.isEmpty || total == 0 then
    throwError "CommonReading audit failed {failures}"
  Lean.logInfo m!"CommonReading checked {total} declarations."
""")
print(f"Checking {len(names)} individual Core guards.")
PY
lean -j1 -DwarningAsError=true "$out/Focused.lean"

compile() {
  if ! lean -j1 -DwarningAsError=true -R "$1" -o "$out/$2.olean" "$1/$2.lean" >"$out/$2.log" 2>&1; then
    cat "$out/$2.log" >&2
    return 1
  fi
}
for m in SeedWords SeedDepth SeedLearner SeedCapacity SeedLimit SeedPractice; do
  compile "$base/learning-seed" "$m"
done
compile "$base/learning-renewal" TwoReadings
compile "$base/learning-seed" SeedBridge
for m in ChangingEffects EffectLevels Contact Scope Turn Reversal; do
  compile "$base/changing-effects" "$m"
done
for m in LearnedReading ContactReading JumpReading Correction CheckReading; do
  compile "$src" "$m"
  python3 - "$src/$m.lean" "$out/$m.log" <<'PY'
from pathlib import Path
import re
import sys

source, log = map(Path, sys.argv[1:])
names = re.findall(r"^theorem (\w+)", source.read_text(), re.M)
answers = log.read_text().splitlines()
if not names or len(names) != len(answers):
    sys.exit(f"{source.name} has missing or extra reports.\n" + log.read_text())
for name, line in zip(names, answers):
    expected = "does not depend on any axioms"
    if source.stem != "LearnedReading" and name != "passive":
        deps = "propext" if name in ("nestedPowers", "probes") else "propext, Quot.sound"
        expected = f"depends on axioms: [{deps}]"
    if not line.endswith(f".{name}' {expected}"):
        sys.exit(f"Unexpected report for {source.name} {name}.\n" + line)
print(f"{source.stem} verified {len(names)} axiom reports.")
PY
done
