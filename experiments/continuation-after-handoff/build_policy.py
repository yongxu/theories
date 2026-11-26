"""AI-written. Compile the source-bound Lean studies and export the policy used in replay."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKAGE = ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean/becoming"
P1 = ROOT / ("_process/research/2026-10-05-generative-foundation-review/root-foundation/"
             "development/four-open-frontiers-astra-2026-11-25/lean/Becoming/EndogenousHeadroomDP.lean.txt")


def compile_and_export():
    with tempfile.TemporaryDirectory(prefix="handoff-lean-") as tmp:
        tree = Path(tmp)
        (tree / "Becoming").mkdir()
        sources = {P1: tree / "Becoming/EndogenousHeadroomDP.lean",
                   HERE / "lean/OperationalBound.lean": tree / "OperationalBound.lean",
                   HERE / "lean/HandoffPolicy.lean": tree / "HandoffPolicy.lean"}
        for source, dest in sources.items():
            shutil.copyfile(source, dest)
        command = [sys.executable, "-B", str(PACKAGE / "scratch_build.py"), str(tree),
                   "Becoming.EndogenousHeadroomDP", "OperationalBound", "HandoffPolicy"]
        report = json.loads(subprocess.check_output(command, cwd=PACKAGE, text=True))
        audits = report["audits"]
        if report["unclean"] or any(a["with_axioms"] for a in audits.values()):
            raise RuntimeError(f"unclean proof audit: {audits}")
        binary = subprocess.check_output(["elan", "which", "lean"], cwd=PACKAGE, text=True).strip()
        env = {**os.environ, "LEAN_PATH": str(tree / ".build")}
        export = HERE / "lean/Export.lean"
        raw = subprocess.check_output([binary, "--run", str(export)], cwd=PACKAGE, env=env, text=True)
        policy = json.loads(raw)
        evidence = {"toolchain": (PACKAGE / "lean-toolchain").read_text().strip(),
                    "closure_modules": report["modules"], "audits": audits,
                    "source_sha256": {str(f.relative_to(ROOT)): sha256(f.read_bytes()).hexdigest()
                                      for f in [*sources, export]}}
        return policy, evidence


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    policy, evidence = compile_and_export()
    for path, value in ((args.out, policy), (args.receipt, evidence)):
        path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
