"""Check measurement, learning, question value and exposure against the local contact-readout replay and locked Mathlib.

Use a trusted --build directory from contact-readout/check.py --save.
The checker compares sources beside reused project objects. Only pass
previously trusted local builds made against those same dependencies.
No downloads, no writes into the source tree or shared build.
"""
import argparse
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LATE = HERE.parent / "quantum-systems" / "late-read"
late = runpy.run_path(str(LATE / "check.py"))
base = late["base"]
ROOT, require = base["ROOT"], base["require"]


def run(cache, formal, out, reuse):
    libs = late["verify"](cache, formal)
    for name in ("Meta", "Arithmetic", "Unfolding", "Observation"):
        rel = Path("Dao/Core") / f"{name}.lean"
        require((cache / rel).read_bytes() == (ROOT / "formal" / rel).read_bytes(), str(rel))
        require((cache / rel.with_suffix(".olean")).is_file(), f"Missing object for {rel}")
    rel = Path("ProbabilityCore/FiniteProbKrylov.lean")
    raw = subprocess.check_output(["git", "show", base["ARCHIVE"] + "/probability-core/" +
                                   rel.as_posix()], cwd=ROOT)
    if (cache / rel).is_file() and (cache / rel.with_suffix(".olean")).is_file():
        require((cache / rel).read_bytes() == raw, "Archive probability source mismatch")
    else:
        (out / rel).parent.mkdir(parents=True, exist_ok=True)
        (out / rel).write_bytes(raw)
    search = os.pathsep.join(map(str, (out, cache, *libs)))
    env = dict(os.environ, LEAN_PATH=search, LEAN_NUM_THREADS="1")
    if (out / rel).is_file():
        subprocess.run(["lean", "-j1", "-R", str(out), "-o", str(out / rel.with_suffix(".olean")),
                        str(out / rel)], cwd=ROOT / "formal", env=env, check=True)
    for name, folder in (("LateRead", LATE), ("Residual", HERE), ("PairEcho", HERE),
                         ("Worth", HERE), ("TwoQuestions", HERE), ("HalfWord", HERE),
                         ("Stake", HERE), ("Recall", HERE), ("Evidence", HERE)):
        src = folder / f"{name}.lean"
        if reuse and name == "LateRead":
            require(src.read_bytes() == (reuse / src.name).read_bytes(), f"Source mismatch: {name}")
            shutil.copyfile(reuse / f"{name}.olean", out / f"{name}.olean")
            continue
        # The direction review also has an unrelated TwoQuestions.lean.
        root = folder.parent if name == "TwoQuestions" else folder
        obj = out / src.relative_to(root).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["lean", "-j1", "-DwarningAsError=true", "-R", str(root),
               "-o", str(obj), str(src)]
        print("Checking", name, flush=True)
        result = subprocess.run(cmd, cwd=ROOT / "formal", env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(result.returncode == 0 and "sorryAx" not in result.stdout, result.stdout)
        if name == "LateRead":
            base["audit"](name, result.stdout, late["CHECKS"])
        else:
            names = re.findall(r"^theorem (\w+)", src.read_text(), re.M)
            require(names, f"No {name} theorem found")
            namespace = "PaidQuestions" if name == "TwoQuestions" else name
            lines = base["audit"](name, result.stdout, {name: (namespace, " ".join(names))})
            print(*lines, sep="\n")
            print(f"OK: {len(lines)} {name} axiom checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True, help="trusted contact-readout build")
    parser.add_argument("--formal", type=Path, default=ROOT / "formal",
                        help="checkout's formal directory with prebuilt pinned Mathlib")
    parser.add_argument("--reuse", type=Path,
                        help="trusted LateRead build with matching .lean file")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(args.build.resolve(), args.formal.resolve(), Path(tmp), args.reuse)
