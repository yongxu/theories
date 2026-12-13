"""Replay each funded actor separately using the archived PC1 loop.

The ledger scorer checks ordering, including prepayments before transfers.
Here we replay the executed net charges to partition the same learning work
into 512 isolated runs. No result from a neighboring run is reused.
"""
import sys
import tempfile
from pathlib import Path

from assess import SEEDS, MODES, load
from fees import ROOT, insist
from fresh import frozen


def independent(folder):
    rows, _ = load(folder)
    count = 0
    with tempfile.TemporaryDirectory() as tmp:
        pc = frozen(Path(tmp)).pc
        lab = pc.archive(ROOT)
        original = pc.PRICE
        try:
            for seed in SEEDS:
                stream = lab.build_episode_stream(lab.generate_seed_geometry(seed), lab.REGIMES[1])
                for mode in MODES:
                    r = rows[seed, mode]
                    for i, (side, world) in enumerate((("L", "stable"), ("R", "turn"))):
                        target = pc.world(lab, stream, world)
                        role = 0 if r["lender"] == "-1" else (1 if int(r["lender"]) == i else -1)
                        fees = (0, original*(1 + role) + int(r["fee_"+side]),
                                original - role*int(r["paid60"]))
                        state = pc.Trial()
                        for k, fee in enumerate(fees):
                            if state.stop:
                                break
                            pc.PRICE = fee
                            pc.run_epoch(lab, pc.epoch(stream, target, k), k, "review", state)
                        state.reserve += role*int(r["paid90"])
                        insist(0 <= state.reserve <= pc.CAP, "terminal cash")
                        actual = (*map(str, state.status()),
                                  "".join(map(str, state.imported)),
                                  ",".join(map(str, state.births)) or "-",
                                  ",".join(f"{t}={g:.17g}" for t, g in state.gains) or "-")
                        expect = tuple(r[side+"_"+field] for field in
                                       "updates built left stop received births gains".split())
                        insist(actual == expect, (seed, mode, side, actual, expect))
                        count += 1
                print("Verified", seed, count, flush=True)
        finally:
            pc.PRICE = original
    insist(count == 512, "account count")
    print("All 512 separate accounts match.")


if __name__ == "__main__":
    independent(Path(sys.argv[1]))
