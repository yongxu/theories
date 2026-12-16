"""Check predictions and vocabulary changes using a trusted contact-readout build."""
import argparse
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LATE = HERE.parent / "quantum-systems" / "late-read"
late = runpy.run_path(str(LATE / "check.py"))
base = late["base"]
ROOT = base["ROOT"]
require = base["require"]
LIB = ("Dao/Core/Persistence", "Dao/Core/Composition", "Dao/Analysis/Probability",
       "Dao/Analysis/ActionValue", "InformationGap", "DecisionSufficiency",
       "GeneralInquiry", "LateRead")
LOCAL = ("LearnedWords", "EchoPrediction", "ThreeWords", "WordEvidence")


def check(args, out):
    cache = args.build.resolve()
    libs = late["verify"](cache, args.formal.resolve())
    # These two modules are used by GeneralInquiry even without ContactRepair.
    for name, src in [("GenerativeCore", "GenerativeCore"),
                      ("InquirySufficiency", "inquiry-root/sufficiency/InquirySufficiency")]:
        raw = subprocess.check_output(["git", "show", base["ARCHIVE"] + "/" + src + ".lean"], cwd=ROOT)
        require((cache / (name + ".lean")).read_bytes() == raw, name)
    for name in ("Meta", "Arithmetic", "Unfolding", "Observation"):
        rel = Path("Dao/Core") / (name + ".lean")
        require((cache / rel).read_bytes() == (ROOT / "formal" / rel).read_bytes(), name)
        if args.reuse:
            require((args.reuse / rel).read_bytes() == (cache / rel).read_bytes(), name)
        (out / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(cache / rel.with_suffix(".olean"), out / rel.with_suffix(".olean"))
    search = os.pathsep.join(map(str, [out, cache, *libs]))
    env = dict(os.environ, LEAN_PATH=search, LEAN_NUM_THREADS="1")
    count = 0
    for name in (*LIB, *LOCAL):
        folder = (ROOT / "formal" if name.startswith("Dao/") else LATE if name == "LateRead"
                  else HERE if name == "GeneralInquiry" or name in LOCAL else HERE.parent)
        src = folder / (name + ".lean")
        dest = out / (name + ".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        if name in LIB and args.reuse and name != "GeneralInquiry":
            require((args.reuse / (name + ".lean")).read_bytes() == src.read_bytes(), name)
            shutil.copy2(args.reuse / (name + ".olean"), dest)
            continue
        cmd = ["lean", "-j1", "-DwarningAsError=true", "-R", str(folder), "-o", str(dest), str(src)]
        print("Checking", name, flush=True)
        res = subprocess.run(cmd, cwd=ROOT / "formal", env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(res.returncode == 0 and "sorryAx" not in res.stdout, res.stdout)
        if name in LOCAL:
            print(res.stdout, end="", flush=True)
            names = re.findall(r"^theorem (\w+)", src.read_text(), re.M)
            require(names, name)
            count += len(base["audit"](name, res.stdout, {name: (name, " ".join(names))}))
    print(f"OK: {count} axiom checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", type=Path, default=ROOT / "formal")
    parser.add_argument("--build", type=Path, required=True, help="contact-readout/check.py --save directory")
    parser.add_argument("--reuse", type=Path, help="trusted intermediate libraries with matching sources")
    with tempfile.TemporaryDirectory() as tmp:
        check(parser.parse_args(), Path(tmp))
