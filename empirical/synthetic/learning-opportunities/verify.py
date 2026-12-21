"""Focused verification of this directory only. Scratch runs never replace the archived records."""
import argparse
import ast
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HOME = Path(__file__).resolve().parent
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS"):
    os.environ[key]="1"


def frozen_copy(folder):
    """Restore only the link relocated in 01f718150f. Do not change archived training sources."""
    plan = Path("inward/PLAN.zh.md")
    source = (HOME / plan).read_bytes()
    original = source.replace(b"history/explorations/direction-review-20261216/learning-history/",
                              b"docs/design/direction-review/learning-history/", 1)
    expected = json.loads((HOME / "fits/fit.json").read_text())["sources"]["PLAN.zh.md"]
    if hashlib.sha256(original).hexdigest() != expected:
        raise ValueError("changed preregistration")
    target = shutil.copytree(HOME, folder, ignore=shutil.ignore_patterns("__pycache__"))
    (target / plan).write_bytes(original)
    return target


def run(*args, cwd=None, stdout=None):
    if cwd is None:
        cwd = HOME
    print("checking", *args[:2], flush=True)
    if stdout:
        with stdout.open("xb") as f:
            subprocess.run([sys.executable,"-B","-O",*args],cwd=cwd,stdout=f,check=True)
    else:
        subprocess.run([sys.executable,"-B","-O",*args],cwd=cwd,check=True)


def equal(a,b):
    if a.read_bytes()==b.read_bytes():
        return
    if a.suffix==".gz" and gzip.decompress(a.read_bytes())==gzip.decompress(b.read_bytes()):
        return
    raise RuntimeError(f"archived result differs: {b}")


def compare_folder(source, ref, expected=None):
    if not any(source.iterdir()):
        raise ValueError(source)
    if expected is None:
        expected = {p.name for p in ref.iterdir() if p.is_file() and not p.name.startswith(".")}
    if {p.name for p in source.iterdir()} != expected:
        raise ValueError(f"files do not match in {ref}")
    for p in source.iterdir():
        equal(p,ref/p.name)


def local(tmp):
    files=list(HOME.rglob("*.py"))
    for src in files:
        tree=ast.parse(src.read_text(),filename=str(src))
        compile(tree,str(src),"exec",optimize=1)
    print("compiled",len(files),"files in memory",flush=True)
    run("-m","unittest","-v","test_protocol")
    run("-m","unittest","-v","test_reopen",cwd=HOME/"reopen")
    out=HOME/"outward"
    run("-m","unittest","-v","test_outward",cwd=out)
    for f in ("outward/audit.py","outward/audit_turn.py","permission/check.py","transfer/check.py",
              "next-learner/audit.py"):
        run(f)
    for program,target in (("inward/score.py","inner.json"),("inward/control.py","control.json")):
        run(program,HOME/"fits",tmp/target)
        equal(tmp/target,HOME/target)
    run("opportunities.py",stdout=tmp/"costs.json")
    equal(tmp/"costs.json",HOME/"costs.json")
    run("handoff/audit.py",tmp/"dual.json")
    equal(tmp/"dual.json",HOME/"handoff/dual.json")
    run("readback/first.py",stdout=tmp/"first.json")
    equal(tmp/"first.json",HOME/"readback/first.json")
    run("advice/audit.py",tmp/"audit.json")
    equal(tmp/"audit.json",HOME/"advice/audit.json")
    run("advice/audit_short.py")
    run("advice/certificate.py")
    run("reopen/audit.py")
    run("reopen/check_weave.py")
    run("reopen/check_success.py")
    run("reopen/why.py")
    for script,record in (("extend.py","extended.json"),("receipts.py","receipt_cost.json")):
        run("reopen/"+script,tmp/record)
        equal(tmp/record,HOME/"reopen"/record)
    run("lab/export.py",tmp/"ledger.js")
    equal(tmp/"ledger.js",HOME/"lab/ledger.js")


def replay(tmp):
    out=tmp/"outward"
    out.mkdir()
    for name in ("experiment.py","run.py","turn.py"):
        shutil.copyfile(HOME/"outward"/name,out/name)
    run("run.py",cwd=out)
    run("turn.py",cwd=out)
    compare_folder(out,HOME/"outward",{"experiment.py","run.py","turn.py","ledger.jsonl.gz",
                                       "score.json","turn.json","turn.jsonl.gz"})
    run("bridge.py",HOME/"fits",tmp/"crossed")
    compare_folder(tmp/"crossed",HOME/"crossed")
    run("readback/check.py",tmp/"readback")
    compare_folder(tmp/"readback",HOME/"readback",{"scores.json","traces.jsonl.gz"})
    run("readback/geometry.py",tmp/"geometry.json")
    equal(tmp/"geometry.json",HOME/"readback/geometry.json")
    run("handoff/assess.py",HOME/"handoff/fits",tmp/"results.json")
    equal(tmp/"results.json",HOME/"handoff/results.json")
    run("advice/ceiling.py",tmp/"ceiling.json")
    equal(tmp/"ceiling.json",HOME/"advice/ceiling.json")
    for name,target in (("next-learner/run.py","next-learner/recorded"),
                        ("advice/run_trial.py","advice/recorded"),
                        ("advice/short.py","advice/short_records"),
                        ("reopen/run.py","reopen/recorded"),("reopen/weave.py","reopen/woven")):
        dest=tmp/target
        dest.parent.mkdir(parents=True,exist_ok=True)
        run(name,dest)
        expected = {"decisions.jsonl.gz","scores.json"} if name=="next-learner/run.py" else None
        compare_folder(dest,HOME/target,expected)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay",action="store_true",help="Also regenerate all scored paths from saved models")
    parser.add_argument("--refit",action="store_true",help="Additionally repeat the two CPU training batches")
    parser.add_argument("--replies",action="store_true",help="Only replay the post hoc reply comparisons")
    args=parser.parse_args()
    if args.replies and (args.refit or args.replay):
        parser.error("--replies is a separate focused check")
    with TemporaryDirectory(prefix="learning-opportunities-") as folder:
        tmp=Path(folder)
        HOME = frozen_copy(tmp / "snapshot")
        if args.replies:
            run("-m", "unittest", "-v", "test_protocol", "test_cost_of_reply", "test_disagreement",
                "test_one_round")
            sys.exit(0)
        local(tmp)
        if args.replay:
            replay(tmp)
        if args.refit:
            run("inward/train.py","--out",tmp/"models")
            compare_folder(tmp/"models",HOME/"fits")
            run("handoff/fit.py",tmp/"second")
            compare_folder(tmp/"second",HOME/"handoff/fits")
    print("Verified saved records. Regenerated paths:",args.replay,"Retrained models:",args.refit)
