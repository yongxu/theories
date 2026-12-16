#!/usr/bin/env bash
# From the physical transfer to the native Wen evidence check.
# Use an isolated build directory, independent of active worktrees.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
review=$(dirname "$here")
root=$(cd "$review/../../.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/return-offer.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
export PATH="$PATH:${CARGO_HOME:-$HOME/.cargo}/bin"
export LEAN_PATH="$tmp" LEAN_NUM_THREADS=1
cd "$root/formal"
for module in ReturnPass ReturnPressure ReturnMeeting ReturnReopen ReturnDeadline; do
  lean -j1 -DwarningAsError=true -R "$review" -o "$tmp/$module.olean" "$review/$module.lean" \
    > "$tmp/$module.log" 2>&1 || { cat "$tmp/$module.log"; exit 1; }
done
cat "$tmp/ReturnDeadline.log"
test "$(grep -c 'does not depend on any axioms' "$tmp/ReturnDeadline.log")" = 9
if grep -qE 'sorryAx|depends on axioms:' "$tmp/ReturnDeadline.log"; then exit 1; fi
lean -j1 -DwarningAsError=true -R "$here" --run "$here/ReturnOffer.lean" > "$tmp/rows" ||
  { cat "$tmp/rows"; exit 1; }

cd "$root"
cargo build -j1 --offline --locked --manifest-path wen/Cargo.toml --target-dir "$tmp/native" \
  -p daoli-wen-skin -p daoli-wen-li -p daoli-wen-ti
d="$tmp/native/debug"
rustc --edition=2021 -Dwarnings -L "dependency=$d" -L "dependency=$d/deps" \
  --extern "daoli_wen_ti=$d/libdaoli_wen_ti.rlib" \
  --extern "daoli_wen_skin=$d/libdaoli_wen_skin.rlib" \
  --extern "daoli_wen_li=$d/libdaoli_wen_li.rlib" \
  "$here/read.rs" -o "$tmp/read"
"$tmp/read" wen/wen-native/00_c0_bootstrap.wenz < "$tmp/rows"
"$tmp/read" wen/wen-native/00_c0_bootstrap.wenz wen/wen-native/04_c4_complete_tree.wenz \
  "$review/feedback-cycle.wenz"
python3 -B "$review/check_reopening.py"
