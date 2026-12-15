"""Export an auditable archive of exploration, reusing the committed trial verdict."""
import gzip
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
STEPS = ("traceback_letters", "reopen", "should_review", "audit_trial", "costs",
         "exchange", "rewrite", "margins")


def verify(archive, names):
    # Check only the named analyses. Frozen tests have a separate grader.
    for key in names:
        if key not in STEPS:
            raise ValueError(key)
        args = [sys.executable, "-B", "-O", key+".py"]
        if key == "audit_trial":
            args.append("trials.jsonl.gz")
        actual = json.loads(subprocess.check_output(args, cwd=HERE))
        if actual != archive[key]:
            raise ValueError(key+" changed")
        print(key, "matched", flush=True)


if __name__ == "__main__":
    with gzip.open(HERE/"evidence.json.gz", "rt") as src:
        archive = json.load(src)
    if sys.argv[1:2] == ["--check"]:
        if len(sys.argv) < 3:
            raise ValueError("give the analyses to check")
        verify(archive, sys.argv[2:])
    else:
        for entry in sys.argv[1:]:
            print(json.dumps(archive[entry], indent=2, allow_nan=False))
        if not sys.argv[1:]:
            print(" ".join(STEPS))
