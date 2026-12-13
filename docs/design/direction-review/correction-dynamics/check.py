"""Compile just this argument in an isolated directory, against cached packages."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from ledger import ROOT, TEST, branch, check, earlier, employment, histories

HERE = Path(__file__).resolve().parent
FORMAL = ROOT/"formal"
FUND = "158d448841ca76046468c6847b6f0f40936e4d7e:docs/design/direction-review/inquiry-inheritance"
ARCHIVE = ("51a1415c6735e7d335ae750331a5ea5ef3d6c4eb:experiments/integrated-correction/"
           "general-framework/generative-basis/lean")
CORE = ("Meta", "Arithmetic", "Unfolding", "Observation", "Persistence", "Composition")
LOCAL = ("CorrectionMenu", "PaidStep", "Receipts", "Information", "Continuations",
         "ReportedStep", "PaidExperiment", "Renewal", "Signal", "Reserve", "Overlap", "Dependencies")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def tickets():
    """Translate only the two matched examples, keeping separate wallets and wire IDs."""
    def stage(t):
        check("personal" not in t, "must start from unspent G")
        bills = [value for _, value in t["bills"]]
        return f'⟨{t["received"]},{t["letter"]},{bills},{bills}⟩'

    lines = ["import Receipts", "open Correction.Receipts", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 4000000"]
    found = []
    for src, old, _, row in histories():
        if src["seed"] != 1268378 or old["rep"] not in (11, 26):
            continue
        prior = earlier(src)
        end, deltas = employment(prior, row, "advance")
        branch(prior, old["gates"], row, end, 0)
        (dl, dr), (l, r), _, _ = prior
        wire = src["trials"]["1/twice/test"]["steps"][-1]["letter"]
        check(row["lexicon"][wire] == prior[2] and row["held"] == [TEST, TEST], "not this F")
        g = row["unspent"]["tails"][0]
        check(g["action"] == "keep" and g["letter"] == wire, "not an unchanged G letter")
        rep = old["rep"]
        found.append(rep)
        save = rep == 11
        trial = row["parties"][1]["ignore"] if save else row["unspent"]
        h, i = trial["later"]
        x, y = g["end"]
        b, c = i["end"]
        check(h["start"] == [x-TEST, y-TEST-TEST*save] and h["received"] == wire,
              "different inputs to H")
        left, right = map(list, zip(*deltas, strict=True))
        lines.extend([f"theorem route{rep} : carry {dl} {dr} {wire} {l} {r}",
                      f"    ⟨{wire},{wire},{left},{right}⟩ {stage(g)}",
                      f"    {stage(h)} {stage(i)} =",
                      f'    some ({x},{y},{str(save).lower()},{i["letter"]},{b},{c+TEST*save}) :=',
                      "  by decide +kernel", f"#print axioms route{rep}"])
    check(found == [11, 26], "missing tape")
    return "\n".join(lines)+"\n"


def sources(dest):
    for name in [*("Dao/Core/"+c for c in CORE), "Dao/Analysis/Probability"]:
        src = name+".lean"
        (dest/src).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(FORMAL/src, dest/src)
        yield name
    for name, src in (("Price", ROOT/"empirical/synthetic/paid-concepts/Price.lean"),
                      ("Funded", FUND+"/Funded.lean"),
                      ("GenerativeCore", ARCHIVE+"/GenerativeCore.lean"),
                      ("InquirySufficiency", ARCHIVE+"/inquiry-root/sufficiency/InquirySufficiency.lean"),
                      ("GeneralInquiry", HERE.parent/"learned-review/GeneralInquiry.lean")):
        out = dest/(name+".lean")
        if isinstance(src, Path):
            shutil.copyfile(src, out)
        else:
            out.write_bytes(subprocess.check_output(["git", "show", src], cwd=ROOT))
        yield name
    for name in LOCAL:
        shutil.copyfile(HERE/(name+".lean"), dest/(name+".lean"))
        yield name
    (dest/"Matched.lean").write_text(tickets(), encoding="utf8")
    yield "Matched"


def compile_all(dest, cache):
    for name in ("lean-toolchain", "lake-manifest.json"):
        check((cache/name).read_bytes() == (FORMAL/name).read_bytes(), "different "+name)
    packages = cache/".lake/packages"
    check((packages/"mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean").is_file(),
          "select an existing compatible cache with --mathlib-from /path/to/formal")
    search = [str(dest), *map(str, sorted(packages.glob("*/.lake/build/lib/lean")))]
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(search))
    count = 0
    for name in sources(dest):
        path = dest/(name+".lean")
        result = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", dest,
                                 "-o", dest/(name+".olean"), path], env=env, cwd=FORMAL,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        check(result.returncode == 0, result.stdout[:5000])
        if name in LOCAL or name == "Matched":
            expected = path.read_text(encoding="utf8").count("#print axioms ")
            lines = result.stdout.strip().splitlines()
            check(len(lines) == expected, result.stdout or "missing axiom report")
            for line in lines:
                if line.endswith("does not depend on any axioms"):
                    continue
                m = re.fullmatch(r"'.+' depends on axioms: \[(.*)\]", line)
                check(m and set(m.group(1).split(", ")) <= ALLOWED, line)
            count += expected
        print(name, "checked", flush=True)
    print(count, "axiom reports within allowance")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mathlib-from", type=Path, default=FORMAL, help="formal/ with cached packages")
    with TemporaryDirectory() as temp:
        compile_all(Path(temp), cli.parse_args().mathlib_from.resolve())
