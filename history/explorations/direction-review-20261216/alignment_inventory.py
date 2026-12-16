"""Reproduce the 14 Dec alignment inventory. Build the named Lean targets first.

Source counts are a census of declarations in this revision's formatting. Only
names matched to theorem entries in the imported environment are checked below.
Historical counts come from saved receipts, never from importing the old project.
"""

from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
FORMAL = ROOT / "formal"
BASE = "experiments/integrated-correction/general-framework/generative-basis/lean/"
GRAPH = "_process/research/2026-10-05-generative-foundation-review/root-foundation/"
IMPORTS = ("Dao.Core", "Dao.Alignment.CoAlignment", "Dao.Alignment.Refinement",
           "Dao.Alignment.GatedRuntime", "Dao.Learning.RelationalGenesis")
QUERY = r"""
open Lean
run_cmd do
  let env ← getEnv
  for (name, ci) in env.constants do
    let some i := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`Dao).isPrefixOf m && ci.isTheorem do continue
    let axioms ← collectAxioms name
    IO.println s!"{m}\t{name}\t{axioms}"
"""


def compiled():
    env = defaultdict(dict)
    with tempfile.TemporaryDirectory() as folder:
        query = Path(folder) / "Scope.lean"
        query.write_text("import Lean\n" + "".join(f"import {m}\n" for m in IMPORTS) + QUERY)
        out = subprocess.check_output(["./lakew", "env", "lean", query], cwd=FORMAL, text=True)
    for line in out.splitlines():
        module, name, deps = line.split("\t")
        env[module][name] = deps
    return env


def current():
    env = compiled()
    groups = defaultdict(Counter)
    pattern = re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)*"
                         r"(?:(?:private|protected|public|noncomputable)[ \t]+)?"
                         r"(?:theorem|lemma)[ \t]+([^ \t\n:({]+)")
    for rank in ("Core", "Alignment", "Analysis", "Learning"):
        for src in sorted((FORMAL / "Dao" / rank).glob("*.lean")):
            path = src.relative_to(FORMAL)
            module = ".".join(path.with_suffix("").parts)
            if module == "Dao.Core.Meta":
                continue
            raw = src.read_text()
            text = raw
            while "/-" in text:
                text, n = re.subn(r"/-(?:(?!/-|-/)[\s\S])*?-/", "", text)
                if not n:
                    raise ValueError(f"Unparsed comment in {src}")
            names = Counter(pattern.findall(text))
            row = groups[rank]
            row["files"] += 1
            row["source"] += sum(names.values())
            if rank != "Core" and module not in IMPORTS:
                continue
            entries = env[module]
            index = FORMAL / ".lake/build/lib/lean" / path.with_suffix(".ilean")
            decls = json.loads(index.read_text())["decls"]
            lines = raw.splitlines()
            matched = entries.keys() & decls.keys()
            for name in matched:
                line = lines[decls[name][4]]
                short = pattern.match(line)[1]
                names[short] -= 1
                if names[short] < 0:
                    raise ValueError(f"Unexpected declaration {name}")
            # Six names lack a decls entry in this toolchain. Require an exact
            # environment hit in their own module, never a substring match.
            for short in +names:
                full = f"{module}.{short}"
                if names[short] != 1 or full in matched or full not in entries:
                    raise ValueError(f"Cannot identify {full}")
                matched.add(full)
            for name in matched:
                if entries[name] != "#[]":
                    raise ValueError(f"{name} depends on {entries[name]}")
            row["matched_without_axioms"] += len(matched)
    for group, row in groups.items():
        print(group, dict(row))
    print("Total", dict(sum(groups.values(), Counter())))


def historical(rev):
    def read(path):
        return json.loads(subprocess.check_output(["git", "show", f"{rev}:{path}"], cwd=ROOT))

    receipt = read(BASE + "becoming/becoming-verification.json")
    graph = read(GRAPH + "THEOREM-CONNECTIVITY.json")
    modules = receipt["modules"]
    if receipt["status"] != "passed" or graph["core_receipt_at_commit"] != receipt["utc"]:
        raise ValueError(f"Check receipt and graph versions at {rev}")
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as git:
        for item in modules:
            name = item["module"]
            path = receipt["source_paths"][name]
            git.stdin.write(f"{rev}:{BASE}{path}\n".encode())
            git.stdin.flush()
            _, kind, size = git.stdout.readline().split()
            digest = sha256(git.stdout.read(int(size))).hexdigest()
            if kind != b"blob" or git.stdout.read(1) != b"\n" or digest != receipt["source_sha256"][name]:
                raise ValueError(f"Source mismatch at {rev} {name}")
            if not item["kernel_checked"] or any(item["axiom_dependencies"].values()):
                raise ValueError(f"Check recorded theorem dependencies at {rev} {name}")
    print(rev, len(modules), "modules,", sum(m["theorems"] for m in modules), "theorems")
    print({k: graph[k] for k in ("spine_theorems", "apart", "apart_roots", "apart_roots_unclassified")})


if __name__ == "__main__":
    for revision in ("e6c24bea4a", "archive/v1-final"):
        historical(revision)
    current()
