"""End to end regeneration. The original generator is used only in this check."""
import json
from pathlib import Path

import returning
from score_return import read

HERE = Path(__file__).resolve().parent


def run():
    rows = read(HERE/"returning.jsonl.gz")
    scores = json.loads((HERE/"return.json").read_text())
    seeds = set(range(1311001,1313049,127)) | {1313048,1311781,*scores["examples"],*scores["harm"]}
    policy = returning.frozen()
    for r in rows:
        if r["seed"] in seeds:
            fresh = returning.start(r["seed"],policy)
            if json.dumps(fresh, separators=(",",":")) != json.dumps(r, separators=(",",":")):
                raise ValueError("replay", r["seed"])
    return sorted(seeds)


if __name__=="__main__":
    print(json.dumps(run()))
