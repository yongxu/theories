"""Every world on a small list, every small accident: which patterns last, and which hold their own outline.

No pattern, body or edge is named anywhere below. Rows of places are Python integers, bit x = place x,
on an unbounded line. A state is (parts, layer 1, ..., layer T). In the eating arm the layers say where
food is missing, and for how long; in the helping arm the one layer says where food is present.
"""
import json
import random
import sys
import time
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEFT, HERE_BIT, RIGHT, FOOD = 1, 2, 4, 8
MAX_WIDTH, MAX_STEPS = 64, 200
SEED = 20261223


def making_rules():
    """Lists of needs for every rule in which parts and food only help and food alone makes nothing."""
    rules = []
    for table in range(1 << 16):
        if table & 1 or table >> FOOD & 1:
            continue
        on = [i for i in range(16) if table >> i & 1]
        if all(table >> (i | b) & 1 for i in on for b in (1, 2, 4, 8)):
            rules.append(tuple(i for i in on if not any(i & b and table >> (i ^ b) & 1 for b in (1, 2, 4, 8))))
    return rules


def reaches():
    return [tuple(d for k, d in enumerate((-1, 0, 1)) if n >> k & 1) for n in range(8)]


def make(needs, a, food):
    out = 0
    for need in needs:
        term = -1
        if need & LEFT:
            term &= a << 1
        if need & HERE_BIT:
            term &= a
        if need & RIGHT:
            term &= a >> 1
        if need & FOOD:
            term &= food
        out |= term
    return out


def touch(reach, a):
    out = 0
    for d in reach:
        out |= a >> d if d >= 0 else a << -d
    return out


class World:
    def __init__(self, needs, reach, eating=True, refill=1):
        self.needs, self.reach, self.eating, self.refill = needs, reach, eating, refill
        self.fate = {}

    def step(self, state):
        """One step; the frame is first moved so that bit 0 is one place further left."""
        state = tuple(row << 1 for row in state)
        a = state[0]
        missing = 0
        for row in state[1:]:
            missing |= row
        food = ~missing if self.eating else missing
        return (make(self.needs, a, food), touch(self.reach, a)) + state[1:-1]

    def follow(self, state):
        """Return 'empty', 'wide', 'open' or the pattern reached, as (phases, places moved per period)."""
        path, where, at = [], {}, 0
        state, low = settle(state)
        fate = None
        while True:
            if state in self.fate:
                fate = self.fate[state]
                break
            if state in where:
                start, begun = where[state]
                fate = (min_first(path[start:]), at - begun)
                break
            if not any(state):
                fate = "empty"
                break
            if width(state) > MAX_WIDTH:
                fate = "wide"
                break
            if len(path) >= MAX_STEPS:
                fate = "open"
                break
            where[state] = (len(path), at)
            path.append(state)
            state, low = settle(self.step(state))
            at += low - 1
        if fate != "open":
            for s in path:
                self.fate[s] = fate
        return fate


def settle(state):
    """Move the frame so that the first place that differs from the background is bit 0."""
    rows = 0
    for row in state:
        rows |= row
    if not rows:
        return state, 0
    low = (rows & -rows).bit_length() - 1
    return tuple(row >> low for row in state), low


def width(state):
    return max(row.bit_length() for row in state)


def min_first(phases):
    k = phases.index(min(phases))
    return tuple(phases[k:] + phases[:k])


def in_one_piece(state):
    """No two neighbouring differing places are more than two apart."""
    rows = 0
    for row in state:
        rows |= row
    return not any(rows >> i & 1 and rows >> i & 7 == 1 and rows >> i + 1 for i in range(rows.bit_length()))


def kind(fate, pattern):
    return "same" if fate == pattern else fate if isinstance(fate, str) else "other"


def probes(world, pattern):
    """Widen, wear, take one part, add one part; every phase; tally of what follows."""
    out = {name: Counter() for name in ("widened", "worn", "one_lost", "one_added")}
    for phase in pattern[0]:
        out["widened"][kind(world.follow(tuple(r | r << 1 for r in phase)), pattern)] += 1
        out["worn"][kind(world.follow(tuple(r & r << 1 for r in phase)), pattern)] += 1
        a, rest = phase[0], phase[1:]
        for i in range(a.bit_length()):
            if a >> i & 1:
                out["one_lost"][kind(world.follow((a ^ 1 << i,) + rest), pattern)] += 1
        room = tuple(r << 1 for r in phase)
        for i in range(width(room) + 1):
            if not room[0] >> i & 1:
                out["one_added"][kind(world.follow((room[0] | 1 << i,) + room[1:]), pattern)] += 1
    return out


def always(tally):
    return bool(tally) and set(tally) == {"same"}


def lasts_unfed(world, pattern):
    """With no food anywhere, are there parts after 64 steps?"""
    needs = [n for n in world.needs if not n & FOOD]
    a = pattern[0][0][0]
    for _ in range(64):
        a = make(needs, a << 1, 0)
        if not a:
            return False
        a >>= (a & -a).bit_length() - 1
        if a.bit_length() > 256:
            return True
    return True


def seeds(layers):
    for code in range(1, 256):
        yield (code & 15, code >> 4) + (0,) * (layers - 1)


def soup(world, own, rng, ring=256, steps=512):
    """Random parts on a ring, food everywhere. Return the separate things left at the end."""
    full = (1 << ring) - 1
    rows = [rng.getrandbits(ring)] + [0] * world.refill

    def turn(row, d):
        return ((row << d) | (row >> ring - d)) & full if d else row
    for _ in range(steps):
        a = rows[0]
        missing = 0
        for r in rows[1:]:
            missing |= r
        out = 0
        for need in world.needs:
            term = full
            if need & LEFT:
                term &= turn(a, 1)
            if need & HERE_BIT:
                term &= a
            if need & RIGHT:
                term &= turn(a, ring - 1)
            if need & FOOD:
                term &= full & ~missing
            out |= term
        eaten = 0
        for d in world.reach:
            eaten |= turn(a, -d % ring)
        rows = [out, eaten] + rows[1:-1]
    things = pieces(rows, ring)
    if things is None:
        return "filled"
    if not things:
        return "empty"
    phases = {p for pattern in own for p in pattern[0]}
    counts = [bodies(t, phases) for t in things]
    return "mixed" if None in counts else "several_own" if sum(counts) > 1 else "one_own"


def bodies(thing, phases):
    """How many own patterns, side by side, make up this thing exactly; None if it is not so made."""
    if not any(thing):
        return 0
    for p in phases:
        w = width(p)
        if tuple(r & (1 << w) - 1 for r in thing) == p:
            rest = bodies(settle(tuple(r >> w for r in thing))[0], phases)
            if rest is not None:
                return rest + 1
    return None


def pieces(rows, ring):
    """Cut the ring where at least two neighbouring places are background; None if there is no such cut."""
    full = (1 << ring) - 1
    used = 0
    for r in rows:
        used |= r
    if not used:
        return []
    cut = next((i for i in range(ring) if not used >> i & 1 and not used >> (i + 1) % ring & 1), None)
    if cut is None:
        return None
    rows = [((r >> cut) | (r << ring - cut)) & full for r in rows]
    used = ((used >> cut) | (used << ring - cut)) & full
    out, i = [], 0
    while used >> i:
        if not used >> i & 1:
            i += 1
            continue
        j = i
        while used >> j & 7 != 0 and used >> j:
            j += 1
        mask = (1 << j) - (1 << i)
        out.append(settle(tuple(r & mask for r in rows))[0])
        i = j
    return out


def shaken(world, pattern, rng, trials=20, noisy=100, quiet=200):
    """At each noisy step each place keeps its old state with chance 1/64. Count returns to the pattern."""
    back = 0
    for _ in range(trials):
        state = pattern[0][0]
        for _ in range(noisy):
            old = tuple(r << 1 for r in state)
            new = world.step(state)
            hold = -1
            for _ in range(6):
                hold &= rng.getrandbits(MAX_WIDTH * 4)
            state = settle(tuple(n & ~hold | o & hold for n, o in zip(new, old)))[0]
            if not any(state) or width(state) > MAX_WIDTH * 2:
                break
        back += world.follow(state) == pattern if width(state) <= MAX_WIDTH else 0
    return back / trials


def one_world(job):
    index, needs, reach, eating, refill = job
    world = World(needs, reach, eating, refill)
    fates, smallest = Counter(), {}
    for seed in seeds(refill if eating else 1):
        fate = world.follow(seed)
        fates[kind(fate, None) if isinstance(fate, str) else "bounded"] += 1
        if not isinstance(fate, str):
            size = bin(seed[0]).count("1") if not any(seed[1:]) else 99
            smallest[fate] = min(size, smallest.get(fate, 99))
    found = []
    for pattern, size in sorted(smallest.items()):
        tally = probes(world, pattern)
        found.append({
            "phases": pattern[0], "moved": pattern[1], "one_piece": all(map(in_one_piece, pattern[0])),
            "smallest_start": size, "unfed": lasts_unfed(world, pattern) if eating else None,
            "probes": {k: dict(v) for k, v in tally.items()},
            "outline": always(tally["widened"]) and always(tally["worn"]),
            "heals": always(tally["one_lost"]), "sheds": always(tally["one_added"])})
    own = [(tuple(map(tuple, f["phases"])), f["moved"]) for f in found if f["outline"] and f["one_piece"]]
    result = {"index": index, "needs": needs, "reach": reach, "eating": eating, "refill": refill,
              "fates": dict(fates), "patterns": found}
    if own and eating:
        rng = random.Random(SEED + index)
        result["soup"] = dict(Counter(soup(world, own, rng) for _ in range(20)))
        result["shaken"] = [shaken(world, p, rng) for p in own]
    return result


def jobs():
    out = []
    for eating, refill in ((True, 1), (False, 1), (True, 2), (True, 3)):
        for needs in making_rules():
            for reach in reaches():
                out.append((len(out), needs, reach, eating, refill))
    return out


def opposed(r):
    return r["eating"] and bool(r["reach"]) and any(n & FOOD for n in r["needs"])


def summary(rows):
    own = [r for r in rows if any(p["outline"] and p["one_piece"] for p in r["patterns"])]
    own_patterns = [p for r in own for p in r["patterns"] if p["outline"] and p["one_piece"]]
    every = [p for r in rows for p in r["patterns"] if p["one_piece"]]
    fates = Counter()
    for r in rows:
        fates.update(r["fates"])
    soups = [r["soup"] for r in own if "soup" in r]
    return {
        "worlds": len(rows), "starts": dict(fates),
        "worlds_with_bounded": sum(bool(r["patterns"]) for r in rows),
        "one_piece_patterns": len(every),
        "one_piece_widened_ever_returns": sum("same" in p["probes"]["widened"] for p in every),
        "one_piece_worn_ever_returns": sum("same" in p["probes"]["worn"] for p in every),
        "worlds_with_own_outline": len(own),
        "own_patterns": len(own_patterns),
        "own_start_from_one_part_worlds": sum(any(p["smallest_start"] == 1 for p in r["patterns"]
                                                  if p["outline"] and p["one_piece"]) for r in own),
        "own_that_stay_in_place": sum(p["moved"] == 0 for p in own_patterns),
        "own_that_last_unfed": sum(bool(p["unfed"]) for p in own_patterns),
        "own_that_heal_any_one_loss": sum(p["heals"] for p in own_patterns),
        "own_that_shed_any_one_extra": sum(p["sheds"] for p in own_patterns),
        "worlds_healing_any_one_loss": sum(any(p["heals"] and p["one_piece"] for p in r["patterns"]) for r in rows),
        "worlds_soup_mostly_several_own": sum(s.get("several_own", 0) > 10 for s in soups),
        "soup_total": dict(sum((Counter(s) for s in soups), Counter())),
        "shaken_mean": round(sum(sum(r["shaken"]) / len(r["shaken"]) for r in own if "shaken" in r) / len(own), 4)
        if own and "shaken" in own[0] else None,
    }


def main():
    begun = time.time()
    with Pool(4) as pool:
        rows = pool.map(one_world, jobs(), chunksize=16)
    arms = {
        "eating_opposed": [r for r in rows if opposed(r) and r["refill"] == 1],
        "eating_not_opposed": [r for r in rows if r["eating"] and r["refill"] == 1 and not opposed(r)],
        "helping": [r for r in rows if not r["eating"]],
        "refill_2_opposed": [r for r in rows if opposed(r) and r["refill"] == 2],
        "refill_3_opposed": [r for r in rows if opposed(r) and r["refill"] == 3],
    }
    result = {"seed": SEED, "seconds": round(time.time() - begun, 1), "python": sys.version.split()[0],
              "arms": {k: summary(v) for k, v in arms.items()},
              "worlds_with_own_outline": [
                  {k: r[k] for k in ("index", "needs", "reach", "refill", "soup", "shaken") if k in r}
                  | {"patterns": [p for p in r["patterns"] if p["outline"] and p["one_piece"]]}
                  for r in rows if any(p["outline"] and p["one_piece"] for p in r["patterns"])]}
    (HERE / "RESULTS.json").write_text(json.dumps(result, ensure_ascii=False, indent=1) + "\n")
    print(json.dumps(result["arms"], indent=1))


if __name__ == "__main__":
    main()
