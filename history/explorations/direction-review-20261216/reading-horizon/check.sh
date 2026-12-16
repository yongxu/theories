#!/usr/bin/env bash
# Local and self-contained. Use this checkout's Lean toolchain and four core files.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here/../../../../formal"
work="$(mktemp -d "${TMPDIR:-/tmp}/reading-horizon.XXXXXXXX")"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
mkdir -p "$work/Dao/Core"
for core in Meta Arithmetic Unfolding Observation; do
  lean -j1 -o "$work/Dao/Core/$core.olean" "Dao/Core/$core.lean"
done

for part in Training Change Horizon; do
  lean -j1 -DwarningAsError=true -R "$here" -o "$work/$part.olean" "$here/$part.lean"
done

results=(learned newborns reached unchanged ordinary after_change same_age
         measured earliest fibers exact_iff sufficient capacity all_horizons
         no_finite_code no_switch partner_matters)
{
  echo 'import Horizon'
  printf '#print axioms ReadingHorizon.%s\n' "${results[@]}"
} > "$work/Check.lean"
lean -j1 -DwarningAsError=true -R "$work" "$work/Check.lean" | tee "$work/report"
for name in "${results[@]}"; do
  grep -Eq "^'ReadingHorizon\.$name' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$" "$work/report"
done
python3 -B -O "$here/replay.py"
