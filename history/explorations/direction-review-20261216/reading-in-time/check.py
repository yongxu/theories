"""Check just the imports for this example, reusing a trusted ContactRepair build."""
import argparse
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REVIEW = HERE.parent
LATE = REVIEW / "quantum-systems/late-read"
late = runpy.run_path(str(LATE / "check.py"))
ROOT = late["ROOT"]
ARCHIVE = late["base"]["ARCHIVE"]
# Same sources as joint-redirection/check.sh. Some other lines use identical
# module names. Keep those names tied to the intended source here.
FOLDERS = (
    "joint-redirection", "causal-order", "causal-order/formation",
    "formed-dependence/neighbors", "formed-dependence", "formed-dependence/division",
    "formed-dependence/composites", "formation-of-concern", "transfer-lean",
    "learning-renewal", "rework",
)
RESOLVE = {
    "Deadline": "joint-redirection", "Feedback": "joint-redirection",
    "CommonTest": "transfer-lean", "Reconsider": "joint-redirection",
    "Correction": "formation-of-concern", "Changing": "formed-dependence/division",
    "Retention": "formed-dependence/division",
}


def sources(name, out):
    if name.startswith("Dao."):
        return ROOT / "formal" / (name.replace(".", "/") + ".lean")
    if name in ("JointPracticeContinuation", "OrganizationalRuleInheritance"):
        src = out / (name + ".lean")
        src.write_bytes(subprocess.check_output(
            ["git", "show", f"{ARCHIVE}/universal-ethics/{src.name}"], cwd=ROOT))
        return src
    folders = [REVIEW / RESOLVE[name]] if name in RESOLVE else [REVIEW / d for d in FOLDERS]
    choices = [p / (name + ".lean") for p in [HERE, LATE, REVIEW, *folders, out]]
    hits = [p for p in choices if p.is_file()]
    if len(hits) != 1:
        raise ValueError((name, hits))
    return hits[0]


def replay(cache, formal, out):
    libs = late["verify"](cache, formal)
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str, [out, cache, *libs])))
    done = {"ContactRepair", "GenerativeCore"}

    def compile_module(name):
        if name in done or name.partition(".")[0] in {"Mathlib", "Std", "Lean", "Init", "Batteries"}:
            return
        src = sources(name, out)
        for dep in re.findall(r"^(?:(?:public|private|meta) )*import ([A-Z][\w.]*)\s*$",
                              src.read_text(), re.M):
            compile_module(dep)
        print("Checking", name, flush=True)
        obj = out / (name.replace(".", "/") + ".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        root = ROOT / "formal" if name.startswith("Dao.") else src.parent
        subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", root, "-o", obj, src],
                       cwd=ROOT / "formal", env=env, check=True)
        done.add(name)

    for name in ["ProofAudit", "Dao.Core.Observation", "LateRead", "SavedCall", "Models", "BornTogether"]:
        compile_module(name)
    modules = sorted(p.stem for p in HERE.glob("*.lean"))
    audit = "".join(f"import {m}\n" for m in ["ProofAudit", *modules])
    audit += "run_cmd Audit.auditModules [" + ", ".join("`" + m for m in modules) + "]\n"
    (out / "ReadingAudit.lean").write_text(audit)
    compile_module("ReadingAudit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True, help="trusted contact-readout --save")
    parser.add_argument("--formal", type=Path, default=ROOT / "formal", help="matching Mathlib build")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        replay(args.build.resolve(), args.formal.resolve(), Path(tmp))
