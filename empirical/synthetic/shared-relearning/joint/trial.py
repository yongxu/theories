"""Paid PC3 execution. Score separately. No synthetic input is generated on import."""
from __future__ import annotations

import dataclasses
import hashlib
import json
import math
from pathlib import Path
import random
import sys

import policy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent))
import pair
from pair import pc

check = pc.require
check(Path(pair.__file__).resolve() == HERE.parent / "pair.py", "wrong PC2")
SEEDS = range(1263301, 1263333)
OLD = ("review", "copy", "reset")
SOLO = OLD + ("local", "probe")
CONTROLS = ("cutL", "cutR", "cutBoth", "other", "replay")
FORCED = ("keep", "switch", "directKeep", "directSwitch")
ARMS = SOLO + CONTROLS + ("joint",) + FORCED


def encode(obj):
    return json.dumps(obj, separators=(",", ":"), allow_nan=False)


def token(packet):
    return hashlib.sha256(encode(packet).encode()).hexdigest() if packet else ""


def task(lib, stream, sine, cosine, side):
    """Environment only. Both continuations use exactly the same random blocks."""
    g = stream.geom
    past, future = [], [[], []]
    for t, (xs, ys) in enumerate(zip(stream.x_batches, stream.y_task_true, strict=True)):
        local, mixed = [], [[], []]
        for x, y in zip(xs, ys, strict=True):
            base = lib.dot(g.c_star, y)
            u = lib.dot(g.u1, x)
            a, b = u * lib.dot(g.u2, x), u * lib.dot(g.u3, x)
            if t < 30:
                local.append(base + (a, b)[side] if t >= g.t_shift else base)
            else:
                mixed[0].append(base + (cosine * a + sine * b))
                mixed[1].append(base + (-sine * a + cosine * b))
        if t < 30:
            past.append(tuple(local))
        else:
            for j in (0, 1):
                future[j].append(tuple(mixed[j]))
    prefix = tuple(past + future[side][:30])
    if not side:
        check(tuple(past) == stream.d_star_batches[:30], "PC1 prefix")
    return [prefix + tuple(future[side ^ change][30:]) for change in (0, 1)]


def worlds(lib, seed):
    geom = lib.generate_seed_geometry(seed)
    angle = math.pi * (1 + random.Random(seed + 20000000).random()) / 6
    worlds = {}
    for side in (0, 1):
        g = dataclasses.replace(geom, seed=seed + side * 10000000)
        stream = lib.build_episode_stream(g, lib.REGIMES[1])
        both = task(lib, stream, math.sin(angle), math.cos(angle), side)
        for epoch, change in ((0, 0), (1, 0), (2, 0), (2, 1)):
            worlds[side, epoch, change] = pc.epoch(stream, both[change], epoch)
    return worlds


def preview(lib, block, n):
    # No seed, latent geometry, other person's observations, true labels or
    # unused suffix crosses into the chooser. Noise already belongs to this batch.
    g = block.geom
    out = []
    for i in range(n):
        x = block.x_batches[0][i]
        base = lib.dot(g.c_star, lib.mat_vec(g.phi0, x))
        error = block.d_star_batches[0][i] - base
        out.append((x, error + block.env_drifts[0] + block.obs_noises[0][i]))
    return out


def actual_loss(lib, block, start, n, full):
    """Bill the actual first n base predictions, not their fitted replacements."""
    g = block.geom
    raw, realized, task_err = 0.0, 0.0, 0.0
    for i, x in enumerate(block.x_batches[0]):
        px = lib.mat_vec(g.phi0, x)
        base = lib.dot(g.c_star, px)
        used = base + policy.effect(lib, start, x)
        truth = block.d_star_batches[0][i]
        raw += (truth - used) ** 2
        realized += (truth - (base if i < n else used)) ** 2
        task_err += sum((y - z) ** 2 for y, z in zip(block.y_task_true[0][i], px, strict=True))
    check(abs((raw + task_err) / 96 - full) < 1e-12, "PC1 first charge disagrees")
    return (realized + task_err) / 96


def order(arm, side, epoch):
    """Which requests are authorized? No data-dependent selection of fees."""
    if arm in OLD:
        return arm
    if epoch == 2:
        if arm in SOLO:
            return "local"
        return arm if arm in FORCED else "choose"
    if arm in ("local", "probe", "other", "replay"):
        return arm
    if arm == "cutBoth" or arm == ("cutL", "cutR")[side]:
        return "cut"
    return "combine"


def scope(request, own, offered, unrelated):
    """Erase withdrawn content before any routing to the decision procedure."""
    if request in ("reset", "probe"):
        return (), ()
    if request in ("copy", "review", "local", "cut"):
        return own, ()
    if request == "other":
        return (), offered
    if request == "replay":
        return own, unrelated
    return own, offered


def choose(lib, request, epoch, own, offered, observations, phi, log):
    if request in OLD or epoch == 0:
        return own
    if epoch == 1:
        if request == "probe":
            return policy.from_probe(lib, phi, observations)
        return policy.combine(lib, own, offered, observations)
    if request == "choose":
        move, card = policy.compare(lib, own, offered, observations)
        if card:
            log["evidence"] = card
    else:
        move = int(request in ("switch", "directSwitch"))
    log["move"] = move
    return (own, offered)[move]


@dataclasses.dataclass(frozen=True)
class End:
    index: int
    cash: int
    packet: tuple
    paid: bool


class Panel:
    """Memoize identical paid executions *within one seed*, never merge accounts."""
    def __init__(self, lib, seed, unrelated):
        self.lib = lib
        self.blocks = worlds(lib, seed)
        self.unrelated = unrelated
        self.record = {"seed": seed, "legs": [], "arms": {}, "packets": {}}
        self.cache = {}

    def leg(self, side, epoch, changed, request, prev=None, peer=None):
        if prev and not prev.paid:
            return prev
        cash = prev.cash if prev else pc.INITIAL
        own, offered = scope(request, prev.packet if prev else (),
                             peer.packet if peer and peer.paid else (), self.unrelated)
        key = side, epoch, changed, request, cash, own, offered
        if key not in self.cache:
            self.cache[key] = self.execute(*key)
        return self.cache[key]

    def execute(self, side, epoch, changed, request, cash, own, offered):
        lib = self.lib
        block = self.blocks[side, epoch, changed]
        t = epoch * 30
        a = pair.Account(reserve=cash, stock=pc.SLOTS - max(0, epoch - 1) * 13, steps=t)
        row = dict(side=side, t=t, change=changed, request=request, cash=cash,
                   fees=[], bills=[], births=[])
        index = len(self.record["legs"])
        self.record["legs"].append(row)

        def end(packet=()):
            row.update(steps=a.steps, stop=a.stop or "paid", left=a.reserve, stock=a.stock,
                       output=token(packet))
            return End(index, a.reserve, packet, not a.stop)

        a.open_epoch(t, (), False)
        if a.stop:
            return end()
        if t:
            row["fees"].append("build")
        review = request == "review" and bool(own)
        read = request not in OLD + ("directKeep", "directSwitch")
        channel = request not in OLD + ("local", "probe")
        for due, name in ((review or read, "check"), (channel, "channel")):
            if due:
                if a.reserve < pc.CHECK:
                    a.stop = name
                    return end()
                a.reserve -= pc.CHECK
                row["fees"].append(name)
        n = (24 if t == 30 else 8) if read else 0
        row.update(own=token(own), offer=token(offered), probe=n)
        examples = preview(lib, block, n)
        start = choose(lib, request, epoch, own, offered, examples, block.geom.phi0, row)
        start = pc.packet(start, "copy")
        row["start"] = token(start)
        for packet in (own, offered, start):
            if packet:
                self.record["packets"][token(packet)] = packet[0]
        if epoch == 1 and start:
            row["overlap"] = [pc.overlap(start[0], q[0]) if q else None for q in (own, offered)]
        learner = lib.generation(block, lib.ARMS[4], eta_def=0.0, arm1_lr=0.14,
                                 inherited=start, muted=False, inspect=review)
        try:
            for i in range(30):
                loss, width, bg = next(learner)
                if not i and n:
                    row["refitLoss"] = loss
                    loss = actual_loss(lib, block, start, n, loss)
                bill = pc.cost(lib, loss, width, bg, bool(t and i == 0), review and i == 0)
                check(bill.need > 0 and width in (4, 6), "invalid batch")
                check(i or width == 4 + 2 * len(start), "wrong initial activation")
                row["bills"].append([bill.need, bill.flow, width])
                if a.reserve < bill.need:
                    a.stop = "floor"
                    return end()
                # Conditional on paying, the original update can use the observed
                # noisy pilot residual minus the fitted term on the same examples.
                born, gain, packet = learner.send(a.reserve / pc.UNIT)
                if born:
                    row["births"].append(a.steps)
                if gain is not None:
                    row["gain"] = gain
                a.steps += 1
                a.reserve = min(pc.CAP, max(0, a.reserve + bill.flow))
            check(next(learner, None) is None, "too many batches")
            packet = pc.packet(packet, "copy")
            if packet:
                self.record["packets"][token(packet)] = packet[0]
            return end(packet)
        finally:
            learner.close()

    def run(self):
        birth = [self.leg(j, 0, 0, "copy") for j in (0, 1)]
        self.record["first"] = [a.index for a in birth]
        for method in ARMS:
            mid = [self.leg(j, 1, 0, order(method, j, 1), birth[j], birth[1-j]) for j in (0, 1)]
            last = [[self.leg(j, 2, change, order(method, j, 2), mid[j], mid[1-j]).index
                     for change in (0, 1)] for j in (0, 1)]
            self.record["arms"][method] = {"second": [a.index for a in mid], "third": last}
        return self.record


def old_packet(lib):
    stream = lib.build_episode_stream(lib.generate_seed_geometry(1262302), lib.REGIMES[1])
    trial = pc.Trial()
    pc.run_epoch(lib, pc.epoch(stream, stream.d_star_batches, 0), 0, "copy", trial)
    q = pc.packet(trial.pair, "copy")
    check(token(q) == "99bfd5ce052275c5f131e58f896efd7f32fd0c0f1678de06283400c047baadf8",
          "unrelated packet changed")
    return q


def run(dest, seeds=SEEDS):
    lib = pc.archive(ROOT)
    other = old_packet(lib)
    with dest.open("x", encoding="utf-8") as out:
        for seed in seeds:
            print(encode(Panel(lib, seed, other).run()), file=out, flush=True)
            print(f"finished {seed}", flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
