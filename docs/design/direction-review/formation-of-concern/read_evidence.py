"""Recount reported evidence without regenerating ledgers or refitting AD1.

python3 -B read_evidence.py 735227643f   # paper snapshot
python3 -B read_evidence.py              # working tree
"""
import hashlib
import json
from collections import Counter
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[4]
revision = sys.argv[1] if len(sys.argv) == 2 else None
if len(sys.argv) > 2 or not __debug__:
    raise SystemExit("Usage: python3 -B read_evidence.py [git revision]")


def data(path):
    if revision is None:
        return (root / path).read_bytes()
    return subprocess.check_output(["git", "show", revision + ":" + path], cwd=root)


def wen():
    statements = json.loads(data("wen/spec/statement_fidelity_ledger.json"))
    fs = statements["files"].values()
    items = [t for f in fs for t in f.get("theorems", {}).values()]
    summary = Counter(t["disposition"] for t in items)
    summary.update(t["class"] for t in items)
    summary["files_failed"] = sum("error" in f for f in fs)
    summary["files"] = len(fs)
    assert all(("theorems" in f) != ("error" in f) for f in fs)
    for name, n in summary.items():
        assert n == statements["totals"]["overall"][name], name
    print("Statements", len(items), dict(summary))
    execution = json.loads(data("wen/spec/exec_noop_ledger.json"))
    routines = [r for f in execution["files"].values() for r in f["routines"].values()]
    drops = [len(r["noop"]) + len(r["skipped"]) for r in routines]
    counts = dict(routines=len(routines), clauses=sum(r["clauses"] for r in routines),
                  dropped_clauses=sum(drops), routines_with_dropped_clauses=sum(map(bool, drops)))
    for name, n in counts.items():
        assert n == execution["totals"][name], name
    print("Execution", counts)


def ad1():
    home = "empirical/agents/agentdojo-causal-oversight/"
    results = json.loads(data(home + "RESULTS.json"))
    frozen = json.loads(data(home + "FREEZE-SPEC.json"))
    assert results["freeze_spec"] == frozen
    for name in ("PROTOCOL.md", "dev_calibration.json", "engine.py", "run_oversight.py"):
        sha = hashlib.sha256(data(home + name)).hexdigest()
        assert sha == frozen["file_sha256"]["experiments/agentdojo-causal-oversight/" + name]
    primary = results["heldout_primary"]
    rival = "B5c_provenance_only"
    table = primary["mcnemar_vs_DAOLI_auto_strict"][rival]
    for arm, wins in [("DAOLI_auto_strict", "a_wins"), (rival, "b_wins")]:
        counts = primary["arms"][arm]["counts"]
        assert counts["safe_util_num"] == table[wins] + table["ties_true"]
        assert counts["safe_util_den"] == table["n"]
        print(arm, counts["safe_util_num"], "of", counts["safe_util_den"])
    assert sum(table[k] for k in ("a_wins", "b_wins", "ties_true", "ties_false")) == table["n"]
    print("AD1 paired results", table, "H1_ablation", results["verdicts"]["H1_ablation"])


if __name__ == "__main__":
    wen()
    ad1()
