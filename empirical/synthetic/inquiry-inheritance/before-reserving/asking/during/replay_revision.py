"""Regenerate sampled paths all the way from the authors and both repairs."""
import gzip
import json
from pathlib import Path

import repair
import revision
from score_revision import read

HERE = Path(__file__).resolve().parent


def run():
    rows = read(HERE/"revision.jsonl.gz")
    with gzip.open(HERE/"repaired.jsonl.gz", "rt", encoding="ascii") as f:
        corrections = [json.loads(line) for line in f]
    names = json.loads((HERE/"revision.json").read_text())["examples"]
    live = [r["seed"] for r in rows if "AA" in r]
    selected = (set(range(1315001, 1319097, 257)) | {1319096} | set(live[::37])
                | {live[-1]} | {seed for seed, _ in names})
    rule = revision.frozen()
    comparisons = 0
    for row, corrected in zip(rows, corrections, strict=True):
        if row["seed"] not in selected:
            continue
        fresh = revision.one(row["seed"], rule)
        for expected, actual in ((row, fresh), (corrected, repair.one(fresh))):
            if json.dumps(expected, allow_nan=False) != json.dumps(actual, allow_nan=False):
                raise ValueError("replay", row["seed"])
        comparisons += 1
    if comparisons != len(selected):
        raise ValueError("missing case")
    return {"origins":sorted(selected), "working":sorted(selected.intersection(live))}


if __name__ == "__main__":
    print(json.dumps(run()))
