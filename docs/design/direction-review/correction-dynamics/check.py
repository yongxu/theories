"""Compile just this argument in an isolated directory, against cached packages."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from ledger import (FIRST, FOUR, LAST, MODES, PHASE, ROOT, TEST, WORK, branch,
                    cases, check, earlier, employment, histories)

HERE = Path(__file__).resolve().parent
FORMAL = ROOT/"formal"
FUND = "158d448841ca76046468c6847b6f0f40936e4d7e:docs/design/direction-review/inquiry-inheritance"
ARCHIVE = ("51a1415c6735e7d335ae750331a5ea5ef3d6c4eb:experiments/integrated-correction/"
           "general-framework/generative-basis/lean")
CORE = ("Meta", "Arithmetic", "Unfolding", "Observation", "Persistence", "Composition")
BECOMING = ("Prelude", "CoreHelpers", "Kernel/FiniteCounting", "Grammar", "GrammarMap",
            "Kernel/Modal", "Kernel/DissipativeOpen", "Kernel/Enriched", "Kernel/Diagonal",
            "GrammarLaws", "Amounts", "Renewal", "Frame", "World", "Witnesses", "Dependence",
            "Restoration", "Arising", "Recurrence", "RenewalBound", "Kernel/PredicateIteration",
            "CommonResponse", "ControlKernel", "ObservedControl", "Viability")
LOCAL = ("CorrectionMenu", "PaidStep", "Receipts", "Information", "Continuations",
         "ReportedStep", "PaidExperiment", "Renewal", "Signal", "Reserve", "Overlap",
         "Passing", "PublicRule", "ObservedPassing", "PaidCourse", "SignalPassing",
         "PublicProgram", "Storage", "FirstInspection", "StoredHandoff", "PublicHistory",
         "Tradeoff", "Dependencies")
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


def four_origins():
    """Feed measured menus to Lean. No policy choices or miss counts are imported."""
    check(FOUR == (1268346, 1268361, 1268378, 1268420) and
          PHASE == ("keep", "reverse") and WORK == ("held", "advance") and
          MODES == ("ignore", "veto", "reopen"), "unexpected table layout")
    keys = [("none", "")] + [(p, m) for p in ("left", "right") for m in MODES]

    def menu(route):
        check(set(route.levels) == set(keys), "need exactly the old seven choices")
        left, _ = route.cash
        check(left >= 0 and route.proposal in ("keep", "reverse", "retire"), "wrong observation")
        grades = [route.levels[key] for key in keys]
        check(all(g in range(4) for g in grades), "wrong grade")
        return f'⟨{left},.{route.proposal},' + ",".join(map(str, grades)) + "⟩"

    groups = {seed: [] for seed in FOUR}
    for row in cases():
        if row.seed in groups:
            equal, advance = (menu(row.routes[w]) for w in ("held", "advance"))
            groups[row.seed].append(f"  ⟨{2*row.rep+row.phase},{equal},{advance}⟩")
    lines = ["import Tradeoff", "namespace Correction.Tradeoff",
             "set_option maxRecDepth 16384", "set_option maxHeartbeats 4000000"]
    origins = ("first", "second", "third", "fourth")
    for label, (seed, rows) in zip(origins, groups.items(), strict=True):
        name = f"rows{seed}"
        lines.extend([f"def {name} : List Row := [", ",\n".join(rows) + "]",
                      f"theorem check{seed} : Checked .{label} {name} := by",
                      "  unfold Checked hitsBest", "  decide +kernel",
                      f"#print axioms check{seed}"])
    lines.append("def data : Data")
    for label, seed in zip(origins, groups, strict=True):
        lines.append(f"  | .{label} => rows{seed}")
    lines.append("theorem checkedData : ∀ s, Checked s (data s)")
    for label, seed in zip(origins, groups, strict=True):
        lines.append(f"  | .{label} => check{seed}")
    lines.extend(["theorem budgets (b : Loss) :",
                  "    ((∃ w f, fits (score data w f) b) ↔ frontier b) ∧",
                  "    ((∃ w, fits (score data w (publicPlan w)) b) ↔ frontier b) :=",
                  "  exact checkedData b",
                  "theorem jointImpossible : ¬ ∃ w f, fits (score data w f) (3,14) :=",
                  "  cannotCombine checkedData", "#print axioms budgets",
                  "#print axioms jointImpossible", "end Correction.Tradeoff"])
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
                      ("RelationalRenewal", ARCHIVE+"/deeper/RelationalRenewal.lean"),
                      ("InquirySufficiency", ARCHIVE+"/inquiry-root/sufficiency/InquirySufficiency.lean"),
                      ("GeneralInquiry", HERE.parent/"learned-review/GeneralInquiry.lean")):
        out = dest/(name+".lean")
        if isinstance(src, Path):
            shutil.copyfile(src, out)
        else:
            out.write_bytes(subprocess.check_output(["git", "show", src], cwd=ROOT))
        yield name
    for module in BECOMING:
        name = "Becoming/"+module
        out = dest/(name+".lean")
        out.parent.mkdir(parents=True, exist_ok=True)
        src = ARCHIVE+"/becoming/"+name+".lean"
        out.write_bytes(subprocess.check_output(["git", "show", src], cwd=ROOT))
        yield name
    name = "ConstructiveSynthesis/PartialObsSynthesisTheory"
    out = dest/(name+".lean")
    out.parent.mkdir(parents=True, exist_ok=True)
    src = ARCHIVE+"/constructive-synthesis/"+name+".lean"
    out.write_bytes(subprocess.check_output(["git", "show", src], cwd=ROOT))
    yield name
    for name in LOCAL:
        shutil.copyfile(HERE/(name+".lean"), dest/(name+".lean"))
        yield name
    (dest/"Matched.lean").write_text(tickets(), encoding="utf8")
    yield "Matched"
    (dest/"FourOrigins.lean").write_text(four_origins(), encoding="utf8")
    yield "FourOrigins"
    shutil.copyfile(HERE/"Results.lean", dest/"Results.lean")
    yield "Results"


def compile_all(dest, cache):
    for name in ("lean-toolchain", "lake-manifest.json"):
        check((cache/name).read_bytes() == (FORMAL/name).read_bytes(), "different "+name)
    packages = cache/".lake/packages"
    check((packages/"mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean").is_file(),
          "select an existing compatible cache with --mathlib-from /path/to/formal")
    search = [str(dest), *map(str, sorted(packages.glob("*/.lake/build/lib/lean")))]
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(search))
    count = 0
    source_hashes = {}
    declarations = []
    for name in sources(dest):
        path = dest/(name+".lean")
        result = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", dest,
                                 "-o", dest/(name+".olean"), path], env=env, cwd=FORMAL,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        check(result.returncode == 0, result.stdout[:5000])
        source_hashes[name+".lean"] = sha256(path.read_bytes()).hexdigest()
        if name == "Results":
            declarations = json.loads(result.stdout)
            check(declarations and len({d["name"] for d in declarations}) == len(declarations),
                  "missing or duplicate results")
            for d in declarations:
                check(d["statement"] and set(d["axioms"]) <= ALLOWED and
                      d["module"]+".lean" in source_hashes, "invalid result "+d["name"])
        elif name in LOCAL or name in ("Matched", "FourOrigins"):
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
    receipt = {"toolchain": (FORMAL/"lean-toolchain").read_text().strip(),
               "sources_sha256": source_hashes, "archive": ARCHIVE, "funded": FUND,
               "ledgers": [FIRST, LAST], "axiom_reports": count, "theorems": declarations}
    (dest/"results.json").write_text(json.dumps(receipt, ensure_ascii=False, indent=2)+"\n",
                                     encoding="utf8")
    print(count, "axiom reports within allowance,", len(declarations), "typed entry points")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mathlib-from", type=Path, default=FORMAL, help="formal/ with cached packages")
    cli.add_argument("--keep", type=Path, metavar="NEW_DIR",
                     help="keep sources, .olean files and results.json in a new directory")
    args = cli.parse_args()
    if args.keep is None:
        with TemporaryDirectory() as temp:
            compile_all(Path(temp), args.mathlib_from.resolve())
    else:
        args.keep.mkdir(parents=True, exist_ok=False)
        compile_all(args.keep.resolve(), args.mathlib_from.resolve())
