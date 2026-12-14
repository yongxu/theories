"""Replay the contact-to-deadline proof, then audit the budget experiments."""
import argparse
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
original = runpy.run_path(str(HERE.parent / "reading-in-time/check.py"))
ROOT = original["ROOT"]


# The original replay includes AtTheReceiver and its dependencies.
MODULES = ["AttachedBits", "BudgetSignal", "LongGuarantee", "BeforeSetting",
           "NoAdvanceNotice", "AtTheFourth"]


def compile_module(cache, formal, out, name, src):
    libs = sorted((formal / ".lake/packages").glob("*/.lake/build/lib/lean"))
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str, [out, cache, *libs])))

    print("Checking", name, flush=True)
    obj = out / (name.replace(".", "/") + ".olean")
    obj.parent.mkdir(exist_ok=True, parents=True)
    subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", src.parent, "-o", obj, src],
                   cwd=ROOT / "formal", env=env, check=True)


def check_budget(cache, formal, out):
    for name in MODULES:
        compile_module(cache, formal, out, name, HERE / f"{name}.lean")
    audit_budget(cache, formal, out)


def audit_budget(cache, formal, out):
    modules = sorted(p.stem for p in HERE.glob("*.lean"))
    if modules != sorted(MODULES):
        raise ValueError("Check the budget module list")
    audit = out / "BudgetAudit.lean"
    audit.write_text("import ProofAudit\n" + "".join(f"import {m}\n" for m in modules)
                     + "run_cmd Audit.auditModules [" + ", ".join("`" + m for m in modules) + "]\n")
    compile_module(cache, formal, out, audit.stem, audit)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True, help="trusted contact-readout --save")
    parser.add_argument("--formal", type=Path, default=ROOT / "formal")
    args = parser.parse_args()
    cache, formal = args.build.resolve(), args.formal.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        original["replay"](cache, formal, out)
        check_budget(cache, formal, out)
