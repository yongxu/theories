"""追加于两候选对照之后，2026-12-13。已知两对失去共同完成，一侧反得。

能否只靠调强弱挽回？同一批 18 对。第 30 批当事人各可挑自己的两对候选轴
之一，用满当代。第 60 批各可取本方或搭档第 30 批所用轴，允许预知各自
实际后续再选。两次费用、材料、六维和 24、8 份基础预测保留。每批都准在看完
整批真实后果后，任取一个实系数使自己的损失最小。不付调参费。算出最有利
的逐批门槛与流量界，再用 PC1 的容量判据倒推。对未来两种处境需同一组第 30
批选择可承受。个人上界甚至准搭档白送其拟用的方向，不要求搭档走到交接处。
另以第 30 批原合成方向作同样的事后放宽。原来每个成功必须仍在上界内。

以本机的单项读数、任务值、基础预测、背景流量为有理数，忽略非负的基础任务
误差，费用按十进制标价，门槛向下取整，流量向上取整。这里只求上界。
预测在 1263301、1263304 中至少有一对仍救不回。报告全部可行和不可行、
哪边、还差多少。若全救回，保留失败。不会拿上界可行去声称真有人会这样学。
"""
import functools
import hashlib
import itertools
import json
import math
from fractions import Fraction as Q
from pathlib import Path
import subprocess

from check_choice import SIDES, options
from check_reuse import ROOT, LEDGER, PC3, DIGEST, SEEDS, frozen_code, reached, require, restricted_trial


def integers(values):
    """Common denominator for binary numbers, with no floating subtraction."""
    pairs = [x.as_integer_ratio() for x in values]
    d = max(b for _, b in pairs)
    return [a*(d//b) for a, b in pairs], d


def least_loss(targets, base, reading):
    """Best real multiplier on one fixed response, including zero pilot entries."""
    values, scale = integers(targets + base)
    z, _ = integers(reading)  # Scaling has no effect on the projection.
    y = [t - b for t, b in zip(values[:96], values[96:], strict=True)]
    require(len(z) == len(y) == 96, "batch width")
    yy, zz = sum(x*x for x in y), sum(x*x for x in z)
    yz = sum(x*w for x, w in zip(y, z, strict=True))
    den = scale*scale*len(y)
    return Q(yy*zz - yz*yz, zz*den) if zz else Q(yy, den)


def optimistic(pc, lab, policy, block, lengths, axis):
    (p, m, _), = axis
    unit = ((p, m, 1.0),)
    g = block.geom
    bills = []
    for t, xs in enumerate(block.x_batches):
        base = tuple(lab.dot(g.c_star, lab.mat_vec(g.phi0, x)) for x in xs)
        z = [policy.effect(lab, unit, x) for x in xs]
        y, bg = block.d_star_batches[t], block.bg_noises[t]
        require(max(map(abs, base + y + tuple(z) + (bg,))) < 1024, "numeric envelope")
        loss = min(least_loss(y, base, [0.0]*n + z[n:]) for n in ((0,) if t else lengths))
        require(loss >= 0, "projection")
        draw = loss + Q("0.54")
        need = math.floor((Q("0.30") + draw)*pc.UNIT)
        flow = math.ceil((Q("0.036") - Q("0.058")*draw + Q(bg))*pc.UNIT)
        bills.append(pc.Cost(need, flow, t == 0, False))
    return bills


def allowances(pc, lab, policy, blocks, cash, axes, lengths=(8,)):
    """Maximum common surplus. Each side must use the same choice until t=60."""
    @functools.cache
    def tape(i, epoch, change, src, choice):
        block = blocks[i,epoch,change]
        return optimistic(pc, lab, policy, block, (24,) if epoch == 1 else lengths, axes[src][choice])

    def room(i, choices):
        mid = tape(i, 1, 0, i, choices[i])
        def margin(change, src):
            path = mid + tape(i, 2, change, src, choices[src])
            amount = pc.required(path, pc.PRICE + 2*pc.CHECK)
            return cash[i] - amount if amount is not None else -math.inf
        return min(max(margin(c, src) for src in SIDES) for c in SIDES)

    all_choices = itertools.product(*(range(len(a)) for a in axes))
    margins = [tuple(room(i, picks) for i in SIDES) for picks in all_choices]
    # Individual maxima may require incompatible choices. Pair uses one assignment.
    return (max(min(m) for m in margins), *(max(x) for x in zip(*margins, strict=True)))


def verify_shortfall(lab, blocks, cash, axes, who, extra, lengths=(8,)):
    """Independent arithmetic for negative margins. Fit an explicit
    rational multiplier, then walk the two prices forward without PC1.required.
    The partner need not survive for this individual upper bound."""
    @functools.cache
    def bills(epoch, change, src, j):
        b = blocks[who,epoch,change]
        (p, m, _), = axes[src][j]
        g = b.geom
        receipt = []
        for t, xs in enumerate(b.x_batches):
            allowed = ((24,) if epoch == 1 else lengths) if t == 0 else (0,)
            errors, shapes = [], []
            for i, (x, target) in enumerate(zip(xs, b.d_star_batches[t], strict=True)):
                base = lab.dot(g.c_star, [lab.dot(v, x) for v in g.phi0])
                errors.append(Q(target) - Q(base))
                u, v = lab.dot(p, x), lab.dot(m, x)
                shapes.append(Q((u*u - v*v)/2))
            def squared_error(n):
                z = [Q(0)]*n + shapes[n:]
                scale = sum(w*w for w in z)
                weight = sum(y*w for y, w in zip(errors, z, strict=True))/scale if scale else Q(0)
                return sum((y - weight*w)**2 for y, w in zip(errors, z, strict=True))/96
            residual = min(squared_error(n) for n in allowed)
            floor = 840000 + math.floor(1000000*residual)
            flow = 4680 + math.ceil(1000000*Q(b.bg_noises[t]) - 58000*residual)
            receipt.append((floor, flow))
        return receipt

    def finishes(start, own, other, change, src):
        balance = start
        for leg in (bills(1, 0, who, own), bills(2, change, src, own if src == who else other)):
            balance -= 792000
            for charge, flow in leg:
                if balance < charge:
                    return False
                balance = max(0, min(3300000, balance + flow))
        return True

    def feasible(b):
        return any(all(any(finishes(b, a, peer, change, src) for src in SIDES) for change in SIDES)
                   for a in range(len(axes[who])) for peer in range(len(axes[1-who])))

    require(0 < extra and cash + extra <= 3300000, "unreachable upper price")
    require(feasible(cash + extra) and not feasible(cash + extra - 1), "wrong shortfall")


def run():
    spec = Path(__file__).read_bytes().split(b'import functools', 1)[0]
    require(hashlib.sha256(spec).hexdigest() ==
            "337db8642bfe1d7d4919988132d7d7f50e23e53f48b4cdc01e02711ff0b98743", "gain spec")
    pc, lab, policy = frozen_code()
    trial = restricted_trial(policy)
    raw = subprocess.check_output(["git", "show", PC3 + ":" + LEDGER], cwd=ROOT)
    require(hashlib.sha256(raw).hexdigest() == DIGEST, "ledger")
    data = {}
    print("seed 2-options(pair,L,R) original-directions(pair,L,R)")
    for seed, line in zip(SEEDS, raw.splitlines(), strict=True):
        p = json.loads(line)
        require(p["seed"] == seed, "order")
        hand = [reached(p, i, False) for i in SIDES]
        if not all(r and r["own"] and r["offer"] and r["start"] for r in hand):
            print(seed, "ineligible")
            continue
        blocks = trial.worlds(lab, seed)
        old = [pc.packet((p["packets"][r["own"]],), "copy") for r in hand]
        cash = [r["cash"] for r in hand]
        menus, original = [], []
        for i in SIDES:
            pilot = trial.preview(lab, blocks[i,1,0], 24)
            menus.append(options(lab, policy, old[i], old[1-i], [x for x, _ in pilot]))
            real = policy.combine(lab, old[i], old[1-i], pilot)
            require(trial.token(real) == hand[i]["start"], "replay")
            original.append([real])
        limited, full = [allowances(pc, lab, policy, blocks, cash, group)
                         for group in (menus, original)]
        done = [all(p["legs"][k]["steps"] == 90 for k in ks) for ks in p["arms"]["joint"]["third"]]
        require(all(not d or room >= 0 for d, room in zip([all(done), *done], full, strict=True)),
                "bound excludes an original success")
        for i in SIDES:
            for room, group in ((limited, menus), (full, original)):
                if room[i+1] < 0 and max(full[i+1], limited[i+1]) >= 0:
                    verify_shortfall(lab, blocks, cash[i], group, i, -room[i+1])
                    print("forward threshold", seed, "LR"[i], -room[i+1])
        data[seed] = limited, full
        print(seed, limited, full)
    require(len(data) == 18, "coverage")
    for k in SIDES:
        print("ceiling", k, "pairs L R", [sum(t[k][i] >= 0 for t in data.values()) for i in range(3)])
    print("one still lost", any(data[s][0][0] < 0 for s in (1263301, 1263304)))


if __name__ == "__main__":
    run()
