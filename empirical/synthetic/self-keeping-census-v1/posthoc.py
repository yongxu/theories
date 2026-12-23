"""After the frozen run, not part of the protocol: stronger shaking, larger starts, older gaps in the food."""
import itertools
import json
import random
from multiprocessing import Pool
from pathlib import Path

import census as c


def shaken(world, pattern, rng, halvings, trials=40, noisy=100):
    """As census.shaken, with each place keeping its old state with chance 1/2**halvings."""
    back = 0
    for _ in range(trials):
        state = pattern[0][0]
        for _ in range(noisy):
            old, new = tuple(r << 1 for r in state), world.step(state)
            hold = -1
            for _ in range(halvings):
                hold &= rng.getrandbits(256)
            state = c.settle(tuple(n & ~hold | o & hold for n, o in zip(new, old)))[0]
            if not any(state) or c.width(state) > 128:
                break
        back += c.width(state) <= c.MAX_WIDTH and world.follow(state) == pattern
    return back / trials


def one(job):
    index, needs, reach, _, refill = job
    world = c.World(needs, reach, True, refill)
    places = {1: 6, 2: 4, 3: 3}[refill]
    patterns = set()
    for start in itertools.product(range(1 << places), repeat=refill + 1):
        fate = world.follow(start) if any(start) else "empty"
        if not isinstance(fate, str):
            patterns.add(fate)
    whole = [p for p in sorted(patterns) if all(map(c.in_one_piece, p[0]))]
    tallies = [(p, c.probes(world, p)) for p in whole]
    own = [p for p, t in tallies if c.always(t["widened"]) and c.always(t["worn"])]
    rng = random.Random(c.SEED + index)
    shake = {k: [shaken(world, p, rng, k) for p in own] for k in (5, 4, 3, 2, 1)} if refill == 1 else {}
    return refill, bool(patterns), bool(own), any(c.always(t["one_lost"]) for _, t in tallies), shake


def main():
    jobs = [j for j in c.jobs() if j[3] and j[2] and any(n & c.FOOD for n in j[1])]
    with Pool(4) as pool:
        rows = pool.map(one, jobs, chunksize=8)
    out = {"larger_or_older_starts": {}}
    for refill, what in ((1, "six places"), (2, "four places, every gap"), (3, "three places, every gap")):
        mine = [r for r in rows if r[0] == refill]
        out["larger_or_older_starts"][f"food back after {refill}"] = {
            "starts": what, "worlds": len(mine), "with_bounded": sum(r[1] for r in mine),
            "own_outline": sum(r[2] for r in mine), "heal_any_one_loss": sum(r[3] for r in mine)}
    shakes = [r[4] for r in rows if r[4] and r[4][1]]
    out["mean_return_after_shaking"] = {
        f"1/{2 ** k}": round(sum(sum(s[k]) / len(s[k]) for s in shakes) / len(shakes), 3) for k in (5, 4, 3, 2, 1)}
    Path(__file__).with_name("POSTHOC.json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
