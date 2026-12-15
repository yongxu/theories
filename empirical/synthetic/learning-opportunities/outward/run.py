"""Generate the preregistered observations. No external dependencies."""
import gzip
import hashlib
import json
from pathlib import Path

from experiment import evaluate

HERE = Path(__file__).resolve().parent
P = 59


def inputs():
    for name, feature in (
        ("bits", lambda a, b: [int(a + b >= P), int(a > b)]),
        ("raw", lambda a, b: [a, b]),
        ("residue", lambda a, b: [(a + b) % P]),
    ):
        yield name, [[feature(a, b) for b in range(P)] for a in range(P)]


def judge(stats):
    def ordered(run):
        return all(run["live"][site]["end"]["found"] > run[control][site]["end"]["found"]
                   for site in ("P", "O") for control in ("shuffle", "late"))

    def total(run, arm):
        return sum(run[arm][site]["end"]["found"] for site in ("P", "O"))

    bits = stats["bits"]
    raw = stats["raw"]
    return {
        "O1": ordered(bits),
        "O2": total(bits, "live") > bits["common"]["rotate"]["end"]["found"],
        "O3": total(bits, "live") > total(bits, "first"),
        "O4": ordered(raw) and total(raw, "live") > raw["common"]["late"]["end"]["found"],
    }


def main():
    stats = {}
    digest = hashlib.sha256()
    with gzip.GzipFile(HERE / "ledger.jsonl.gz", "wb", mtime=0) as ledger:
        for name, table in inputs():
            def save(row):
                line = (json.dumps(dict(view=name, **row), separators=(",", ":")) + "\n").encode()
                digest.update(line)
                ledger.write(line)

            stats[name] = evaluate(table, p=P, ledger=save)
    result = dict(tests=judge(stats), ledger_sha256=digest.hexdigest(), totals=stats)
    (HERE / "score.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result["tests"], result["ledger_sha256"])


if __name__ == "__main__":
    main()
