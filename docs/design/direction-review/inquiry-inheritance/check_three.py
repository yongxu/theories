"""Compile the fixed three-outcome question with the old vocabulary and contact results.

Use a trusted contact-readout/check.py --save build matching this tree.
--reuse can point at a trusted previous run of this script stored by
--save. Compare every reused source. Rebuild all local proofs.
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
WORDS = HERE.parent/"learned-review"
up = runpy.run_path(str(WORDS/"check_words.py"))
late, base, require, root = (up[x] for x in ("late","base","require","ROOT"))
PROOFS = ("Ternary", "Tuned", "Samples", "Transfer", "Separate", "OneMode", "LocalForms", "Blur")


def exercise(args,dest):
    cache = args.build.resolve()
    libs = late["verify"](cache,args.formal.resolve(),True)
    for mod,src in (("GenerativeCore","GenerativeCore"),
                    ("InquirySufficiency","inquiry-root/sufficiency/InquirySufficiency"),
                    ("LivingLanguageDynamics/CoLexicalization",
                     "living-language-dynamics/LivingLanguageDynamics/CoLexicalization")):
        raw = subprocess.check_output(["git","show",base["ARCHIVE"]+"/"+src+".lean"],cwd=root)
        require((cache/(mod+".lean")).read_bytes()==raw,mod)
        require((cache/(mod+".olean")).is_file(),mod)
    for name in ("Meta", "Arithmetic", "Unfolding", "Observation"):
        rel = Path("Dao/Core") / (name+".lean")
        require((cache/rel).read_bytes()==(root/"formal"/rel).read_bytes(),str(rel))
        if args.reuse:
            require((args.reuse/rel).read_bytes()==(cache/rel).read_bytes(),str(rel))
        (dest/rel).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(cache/rel,dest/rel)
        shutil.copyfile(cache/rel.with_suffix(".olean"),dest/rel.with_suffix(".olean"))
    env = dict(os.environ,LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join(map(str,[dest,cache,*libs])))
    modules = [*up["LIB"],*up["LOCAL"],"SelectiveRead",*PROOFS]
    for name in modules:
        folder = (root/"formal" if name.startswith("Dao/") else
                  up["LATE"] if name in ("SelectiveRead","LateRead") else
                  WORDS if name=="GeneralInquiry" or name in up["LOCAL"] else
                  HERE if name in PROOFS else HERE.parent)
        src = folder/(name+".lean")
        out = dest/(name+".olean")
        out.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(src,out.with_suffix(".lean"))
        if args.reuse and name not in PROOFS:
            require((args.reuse/(name+".lean")).read_bytes()==src.read_bytes(),name)
            shutil.copyfile(args.reuse/(name+".olean"),out)
            continue
        print("Checking",name,flush=True)
        cmd = ["lean","-j1","-DwarningAsError=true","-R",str(folder),"-o",str(out),str(src)]
        proc = subprocess.run(cmd,cwd=root/"formal",env=env,text=True,stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        require(proc.returncode==0 and "sorryAx" not in proc.stdout,proc.stdout)
        if name in late["CHECKS"]:
            base["audit"](name,proc.stdout,late["CHECKS"])
        if name in up["LOCAL"] or name in PROOFS:
            names = re.findall(r"^theorem (\w+)",src.read_text(),re.M)
            require(names,"No theorems")
            lines = base["audit"](name, proc.stdout,{name:(name," ".join(names))})
            if name in PROOFS:
                print(*lines,sep="\n")
            print("OK:",len(lines),name,"axiom checks")


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build",type=Path,required=True)
    p.add_argument("--formal",type=Path,default=root/"formal")
    p.add_argument("--reuse",type=Path)
    p.add_argument("--save",type=Path)
    a = p.parse_args()
    if a.save:
        path = a.save.resolve()
        require(not path.is_relative_to(root),"Choose a path outside the worktree")
        path.mkdir()
        exercise(a,path)
    else:
        with TemporaryDirectory() as tmp:
            exercise(a,Path(tmp))
