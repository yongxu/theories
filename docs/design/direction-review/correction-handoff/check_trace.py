"""Extract the 1268346/19 bills and verify each private history in Lean."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from original import ROOT, cases, require, rows, snapshot
from verify import AUDIT

HERE = Path(__file__).resolve().parent
PRICE_SOURCE = "158d448841ca76046468c6847b6f0f40936e4d7e"


def charges(steps, who):
    tape = []
    for step in steps:
        for kind, amount in step["bills"]:
            tape.append(amount)
            if kind == "select" and step.get("personal", {}).get("payer") == who:
                tape.append(-step["personal"]["amount"])
    return tape


def employment(row, who):
    offsets = {a["index"]: a["offset"] for a in row["advances"]}
    require(len(offsets) == 5 and not any(a["owed"] for a in row["advances"]), "unsettled offer")
    tape = []
    for i, bill in enumerate(row["work"]):
        x = offsets.get(i, 0) * (1 if who == 0 else -1)
        tape.extend([x-25088, bill["income"], -x])
    return tape


def witness(folder):
    records = zip(cases(folder), rows(HERE/"ledger.jsonl.gz"), rows(HERE/"advance.jsonl.gz"), strict=True)
    (src, _), base, row = next(t for t in records if (t[2]["seed"], t[2]["rep"]) == (1268346, 19))
    prior = src["trials"]["1/twice/test"]["steps"]
    a, f, cash = [240288, 273908], [74975, 108595], [290984, 324604]
    require(a == prior[0]["start"] and f == prior[2]["end"] == base["end"] and
            row["end"] == cash and len(row["work"]) == 53, "wrong history")
    arms = row["parties"][1]
    reopened = arms["reopen"]
    lines = ["import PaidObjection", "open PaidObjection", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 4000000", "#print axioms PaidConcepts.exact"]

    def lemma(name, initial, final, tape, reserve=0):
        left, right = [tape(w) for w in (0, 1)]
        require(all(type(x) is int for x in left+right), "not a signed bill")
        l, r = initial
        u, v = final
        lines.extend([f"theorem {name} : path {l} {r} {reserve} {left} {right} {u} {v} :=",
                      "  (checkPath _ _ _ _ _ _ _).mp (by decide +kernel)", f"#print axioms {name}"])

    def leg(name, initial, final, t):
        require(initial == t["start"] and final == t["end"], "wrong private endpoint")
        lemma(name, initial, final, lambda who: charges([t], who))

    lemma("toF", a, f, lambda who: charges(prior, who))
    lemma("toG", f, cash, lambda who: employment(row, who), 65536)
    leg("ifRefused", f, [38611, 55847], base["parties"][1]["reopen"]["tails"][0])
    leg("ifSilent", cash, [241832, 275452], row["unspent"]["tails"][0])
    leg("ifIgnored", cash, [241832, 259068], arms["ignore"]["tails"][0])
    leg("ifNoise", cash, [241832, 259068], arms["noise"]["tails"][0])
    leg("ifHeard", cash, [273580, 290816], reopened["tails"][0])
    leg("ifReversed", cash, [274606, 291842], reopened["tails"][1])
    h, i = reopened["later"]
    require(h["start"] == [257196, 274432] and h["end"] == i["start"], "lost transmission")
    lemma("toI", [273580, 290816], [154919, 172155],
          lambda who: [-16384]+charges([h, i], who))
    return "\n".join(lines)+"\n"


def check(dest, mathlib):
    formal = ROOT / "formal"
    for name in ("lean-toolchain", "lake-manifest.json"):
        require((formal/name).read_bytes() == (mathlib/name).read_bytes(), "different Lean environment")
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=mathlib,
                                     text=True).strip()
    env = dict(os.environ, LEAN_PATH=str(dest)+os.pathsep+search)
    (dest/"Dao/Core").mkdir(parents=True)
    pinned = "docs/design/direction-review/inquiry-inheritance"
    for name in ("Stake", "Prefix", "Funded"):
        ref = PRICE_SOURCE if name == "Funded" else AUDIT
        code = subprocess.check_output(["git", "show", f"{ref}:{pinned}/{name}.lean"], cwd=ROOT)
        (dest/(name+".lean")).write_bytes(code)
    (dest/"Bills.lean").write_text(witness(snapshot(dest/"historical")))
    targets = [(formal, "Dao/Core/"+s) for s in ("Meta", "Arithmetic", "Unfolding", "Observation")]
    targets += [(ROOT/"empirical/synthetic/paid-concepts", "Price"), (dest, "Funded"),
                (dest, "Stake"), (dest, "Prefix"), (HERE, "PaidObjection"), (dest, "Bills")]
    for source, name in targets:
        result = subprocess.run(["lean", "-j2", "-DwarningAsError=true", "-R", source,
                                 "-o", dest/(name+".olean"), source/(name+".lean")],
                                cwd=formal, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        require(result.returncode == 0, result.stdout[:3000]+result.stdout[-500:])
        print(name, "compiled", flush=True)
        if name in ("PaidObjection", "Bills"):
            lines = result.stdout.strip().splitlines()
            expected = 12 if name == "PaidObjection" else 10
            if name == "PaidObjection":
                for theorem in ("minimumMiss", "feeBand"):
                    tag = f"'PaidObjection.{theorem}' "
                    require(sum(line.startswith(tag) for line in lines) == 1, tag)
            require(len(lines) == expected and all(line.endswith(("does not depend on any axioms",
                    "depends on axioms: [propext, Classical.choice, Quot.sound]",
                    "depends on axioms: [propext]")) for line in lines), result.stdout)
            print(result.stdout, end="", flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mathlib-from", type=Path, default=ROOT/"formal",
                     help="formal/ with matching cached Lake packages")
    with TemporaryDirectory() as temp:
        check(Path(temp), cli.parse_args().mathlib_from.resolve())
