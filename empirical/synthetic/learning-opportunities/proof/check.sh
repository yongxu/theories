#!/bin/sh
# From this checkout. Leave isolated object files in a private temporary directory.
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$here/../../../../formal"
export LEAN_NUM_THREADS=1
./lakew build Dao.Core.Observation
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/*.olean "$tmp"/checks; rmdir "$tmp"' EXIT
path=$(./lakew env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$path"
for file in Questions Carry Opportunity Readback Certificate Coordinates Advice Menus Reopen TwoQuestions Witnesses; do
    lean -j1 -DwarningAsError=true -R "$here" -o "$tmp/$file.olean" "$here/$file.lean"
done
lean -j1 -DwarningAsError=true -R "$here" "$here/Check.lean" > "$tmp/checks"
cat "$tmp/checks"
python3 -B - "$tmp/checks" <<'PY'
import re
import sys
from pathlib import Path

messages = Path(sys.argv[1]).read_text()
verdicts = re.findall(r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", messages)
found = {a.strip() for group in verdicts for a in group.split(',') if a.strip()}
if len(verdicts) != 42 or not found <= {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit("unexpected dependency or missing verdict: " + str(found))
PY
