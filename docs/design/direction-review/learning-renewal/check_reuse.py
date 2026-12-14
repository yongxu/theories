"""附加对照的事前判断，2026-12-13。已知 PC3 总账与第一轮二次分析。
复核已发表的同一批记录，不声称新样本检验。固定下面的对照后才重新取得输入。

分母为 32 对，分析第 30 批双方都取得非零旧包的 18 对、36 侧。其余逐对列出。
使用 PC3 当批已付费的前 24 份带噪残差，重建原投影前的两个系数。实验臂 J
采用原记录，S 将这两个系数直接作用在旧的两份数值输出上。前 24 份同样用基础
预测并入账。其余费用按六维匹配，另核给 S 计八维。逐侧重新算开工门槛和
当批能否更新，不假定替换过后仍会有原轨迹。重现不了 J 的新包和原账就停止。

甲 猜想至少一侧 S 即使同价仍付不起，但 J 能付。必须严格改变一次支付结果。
乙 只看后 72 份。即使事后挑两个旧输出的最佳仿射组合，仍至少一侧 J 更准，
   也至少一侧 J 更差。这个事后办法看了真值，不能交给当事人。另算把 J 正交
   投回同一仿射空间后损失的变化，隔离 J 在旧仿射空间以外那一部分的作用。
丙 按生成器的连续高斯输入律另算期望损失。猜想 J 比最佳旧仿射组合更准和更差
   各有至少一侧，而且各至少一侧与乙的方向一致。环境方向只供期望与事后计分。

三项单列。乙、丙均以均方差绝对差不超过 1e-10 计平。记录每个相反方向。
不开新种子、不补未来账。原 PC3 的裁决保持原样，不能用这些对照改判。
"""
import dataclasses
import hashlib
import json
import math
import random
import runpy
import subprocess
from collections import Counter
from pathlib import Path
from types import SimpleNamespace

import ask_again
from check_combination import HERE, LEDGER, PC3, DIGEST, SEEDS, reached, require

ROOT = HERE.parents[3]
PROTOCOL = "f2b6fe455ea356601ad5feb2520ed44757895c060b8cb9baad78e4cdcc23fbcf"
RUN = "45457b7393b2b1aafe94bef7e2bb83ca32a839fabd4f231d27433f784a33316d"
POLICY = "dfa7449ebfef63be67083d87051730cac148b3c2dfbe4189efa1e9458ebd4a20"


def frozen_code():
    plan = (HERE / "check_reuse.py").read_bytes().split(b'import dataclasses', 1)[0]
    require(hashlib.sha256(plan).hexdigest() == PROTOCOL, "follow-up spec")
    path = ROOT / "empirical/synthetic/paid-concepts/run.py"
    require(hashlib.sha256(path.read_bytes()).hexdigest() == RUN, "PC1")
    pc = SimpleNamespace(**runpy.run_path(str(path)))
    source = LEDGER.rsplit("/", 1)[0] + "/policy.py"
    raw = subprocess.check_output(["git", "show", PC3 + ":" + source], cwd=ROOT)
    require(hashlib.sha256(raw).hexdigest() == POLICY, "PC3")
    policy = {}
    exec(compile(raw, source, "exec"), policy)
    return pc, pc.archive(ROOT), SimpleNamespace(**policy)


def draw(lab, seed, side):
    g = dataclasses.replace(lab.generate_seed_geometry(seed), seed=seed + 10000000*side)
    stream = lab.build_episode_stream(g, "R_NONLINEAR_INTERACTION")
    theta = math.pi*(1 + random.Random(seed + 20000000).random())/6
    c, s = math.cos(theta), math.sin(theta)
    w, z = (-s, c) if side else (c, s)
    v = tuple(w*a + z*b for a, b in zip(g.u2, g.u3, strict=True))
    xs, pilot, target = stream.x_batches[30], [], []
    truth_and_base, task_loss = [], 0.0
    for i, x in enumerate(xs):
        a, b, e = (lab.dot(x, u) for u in (g.u1, g.u2, g.u3))
        truth = lab.dot(g.c_star, stream.y_task_true[30][i]) + (w*(a*b) + z*(a*e))
        px = lab.mat_vec(g.phi0, x)
        base = lab.dot(g.c_star, px)
        truth_and_base.append((truth, base))
        task_loss += sum((z - f)**2 for z, f in zip(stream.y_task_true[30][i], px, strict=True))
        y = truth - base
        target.append(y)
        if i < 24:
            pilot.append((x, y + stream.env_drifts[30] + stream.obs_noises[30][i]))
    return xs, pilot, target, stream.bg_noises[30], (g, v), (truth_and_base, task_loss)


def same_information(lab, policy, own, offer, pilot):
    """Ridge fit before fitting the one-pair replacement. No other data here."""
    a = [policy.effect(lab, own, x) for x, _ in pilot]
    b = [policy.effect(lab, offer, x) for x, _ in pilot]
    y = [t for _, t in pilot]
    aa = lab.dot(a, a) + policy.RIDGE
    bb = lab.dot(b, b) + policy.RIDGE
    ab, ay, by = lab.dot(a, b), lab.dot(a, y), lab.dot(b, y)
    det = aa*bb - ab*ab
    require(det > 0, "ridge fit")
    return ((bb*ay - ab*by)/det, (aa*by - ab*ay)/det)


def contrasts(cov, bias):
    """cov in order old A, old B, new J, true Y. Positive means J improves."""
    a, b, j, y = cov
    det = a[0]*b[1] - a[1]*a[1]
    require(det > 1e-12, "singular old scores")
    def proj(u, v):
        return ((b[1]*u[0]-a[1]*u[1])*v[0] + (a[0]*u[1]-a[1]*u[0])*v[1])/det
    affine = y[3] - proj(y, y)
    loss = j[2] + y[3] - 2*j[3] + bias**2
    # P J is the orthogonal projection onto the old affine space, preserving mean.
    outside = j[2] - proj(j, j)
    delta = 2*(j[3] - proj(j, y)) - outside
    require(affine >= -1e-10 and outside >= -1e-10 and delta >= affine-loss-1e-10, "projection")
    return affine - loss, delta


def on_batch(outputs):
    means = [sum(v)/len(v) for v in outputs]
    rows = [[x-m for x in v] for v, m in zip(outputs, means, strict=True)]
    cov = [[sum(x*y for x, y in zip(a, b, strict=True))/72 for b in rows] for a in rows]
    return contrasts(cov, means[2]-means[3])


def on_gaussian(lab, geom, pkts):
    g, v = geom
    kernel = lab.complete_kernel_basis(list(g.phi0) + [list(g.v_nuis)], lab.DIM)
    # Columns of the generator on standard normal coordinates.
    axes = list(g.phi0) + [[lab.SIGMA_NUIS*x for x in g.v_nuis]] + kernel
    def coords(u):
        return tuple(lab.dot(x, u) for x in axes)
    terms = [[(c/2, coords(p)), (-c/2, coords(m))] for ((p, m, c),) in pkts]
    terms.append([(sgn/4, coords([x+sgn*y for x, y in zip(g.u1, v, strict=True)]))
                  for sgn in (1, -1)])
    def cov(a, b):
        return 2*sum(r*s*lab.dot(u, v)**2 for r, u in a for s, v in b)
    means = [sum(c*lab.dot(u, u) for c, u in f) for f in terms]
    return contrasts([[cov(a, b) for b in terms] for a in terms], means[2]-means[3])


def reask_test(lab, policy, packets, pilot, inputs, reference, bill, actual, mode):
    calls = [0, 0]
    def meter(i, packet):
        def query(x):
            calls[i] += 1
            return policy.effect(lab, packet, x)
        return query
    old = [meter(i, q) for i, q in enumerate(packets)]
    limit = 300 if mode == "all" else 53
    try:
        later, offsets = ask_again.install(lab, policy, old, pilot, mode)
    except (ArithmeticError, ValueError) as exc:
        return math.inf, False, tuple(calls), str(exc)
    require(calls == [limit, limit], "calibration budget")
    answers = [later(x) for x in inputs]
    require(calls == [limit + 3*len(inputs)]*2, "prediction budget")
    error = max(abs(j - k) for j, k in zip(answers, reference, strict=True))
    return error, bill(answers, 6) == actual, limit, offsets


def check(pc, lab, policy, panel, side, install_log):
    r = reached(panel, side, False)
    if not r or not all(r[k] for k in ("own", "offer", "start")):
        return None
    packets = [(panel["packets"][r[k]],) for k in ("own", "offer", "start")]
    if not all(p[0][2] for p in packets):
        return None
    a, b, new = packets
    xs, pilot, y, bg, geom, (cost_data, task_loss) = draw(lab, panel["seed"], side)
    reconstructed = policy.combine(lab, a, b, pilot)
    raw = json.dumps(reconstructed, separators=(",", ":"), allow_nan=False).encode()
    require(hashlib.sha256(raw).hexdigest() == r["start"], "different packet")
    u, v = same_information(lab, policy, a, b, pilot)
    scores = [[policy.effect(lab, q, x) for x in xs[24:]] for q in packets]
    direct = [u*x + v*z for x, z in zip(*scores[:2], strict=True)]
    def bill(rest, width):
        require(len(rest) == len(cost_data) - 24, "test count")
        realized = 0.0
        for i, (true, base) in enumerate(cost_data):
            realized += (true - (base if i < 24 else base + rest[i-24]))**2
        return pc.cost(lab, (realized + task_loss)/96, width, bg, True, False)
    actual = bill(scores[2], 6)
    require(r["bills"][0] == [actual.need, actual.flow, 6], "different charge")
    # A distinct audit. The relearner has neither the true residuals
    # nor the new packet, and sees the old packets only as callables.
    if install_log is not None:
        install_log["cross"].append(ask_again.cross_rank(panel["packets"], r))
        for mode in ("all", "fixed", "adaptive"):
            install_log[mode].append(reask_test(
                lab, policy, (a, b), pilot, xs[24:], scores[2], bill, actual, mode))
    left = r["cash"] - sum(pc.PRICE if f == "build" else pc.CHECK for f in r["fees"])
    alt6, alt8 = bill(direct, 6).need, bill(direct, 8).need
    binary = tuple(int(actual.need <= left) - int(alt <= left) for alt in (alt6, alt8))
    return (actual.need, alt6, alt8, left, *binary,
            *on_batch(scores + [y[24:]]), *on_gaussian(lab, geom, packets))


def sign(x):
    return int(x > 1e-10) - int(x < -1e-10)


def run(calls=False):
    install_log = {k: [] for k in ("all", "fixed", "adaptive", "cross")} if calls else None
    if calls:
        ask_again.verify_spec()
    pc, lab, policy = frozen_code()
    raw = subprocess.check_output(["git", "show", PC3 + ":" + LEDGER], cwd=ROOT)
    require(hashlib.sha256(raw).hexdigest() == DIGEST, "ledger")
    print("side J S6 S8 balance paid-diff6 paid-diff8 oracle72 outside72 oracleGaussian outsideGaussian")
    results = {}
    for seed, line in zip(SEEDS, raw.splitlines(), strict=True):
        panel = json.loads(line)
        require(panel["seed"] == seed, "order")
        for side in (0, 1):
            who = str(seed) + "LR"[side]
            row = check(pc, lab, policy, panel, side, install_log)
            if row:
                results[who] = row
                print(who, *row[:6], *(f"{x:+.8f}" for x in row[6:]))
            else:
                print(who, "ineligible")
    require(len(results) == 36, "coverage")
    for i, name in enumerate("paid6 paid8 oracle72 outside72 oracleGaussian outsideGaussian".split(), 4):
        print(name, dict(Counter(sign(row[i]) for row in results.values())))
    print("lower matched fee", dict(Counter(sign(r[1]-r[0]) for r in results.values())))
    tab = Counter((sign(r[6]), sign(r[8])) for r in results.values())
    print("joint signs", dict(tab))
    print("甲", any(r[4] > 0 for r in results.values()))
    print("乙", {1, -1} <= {sign(r[6]) for r in results.values()})
    print("丙", tab[1, 1] > 0 and tab[-1, -1] > 0)

    if calls:
        lower, off_span = zip(*install_log.pop("cross"), strict=True)
        print("cross blocks", min(lower), max(lower), "pass", min(lower) > 0)
        print("max off span bound per unit coefficient", max(off_span))
        for mode, rows in install_log.items():
            errors, same, counts, pairs = zip(*rows, strict=True)
            print(mode, "per program", dict(Counter(counts)), "max gap", max(errors),
                  "matching bills", sum(same), "pass", max(errors) <= 1e-8 and all(same))
            print("first pair offsets, zero-based", pairs[:2])
            for who, info, bound in zip(results, rows, lower, strict=True):
                if info[0] > 1e-8 or not info[1] or not bound:
                    print("failure", mode, who, info)


def restricted_trial(policy, combine=None):
    """Instantiate only the pinned PC3 module, replace only its combine callback."""
    import sys
    import types

    pair_path = ROOT / "empirical/synthetic/shared-relearning/pair.py"
    require(hashlib.sha256(pair_path.read_bytes()).hexdigest() ==
            "b4030c7477d80426537ba114745d6cfaf203f4fbde416aaef64c9af1cc072f42", "PC2")
    name = LEDGER.rsplit("/", 1)[0] + "/trial.py"
    raw = subprocess.check_output(["git", "show", PC3 + ":" + name], cwd=ROOT)
    require(hashlib.sha256(raw).hexdigest() ==
            "ffc28cc8385924f2aeb96b83bfe88995d6ec83351ae2e486793f95e8f875f488", "PC3 trial")

    def reask(lab, own, offered, observations):
        programs = [lambda x, q=q: policy.effect(lab, q, x) for q in (own, offered)]
        # The learner receives only the one numerical pair; no callable or
        # calibration record is given to the account, the updates or the heir.
        return ask_again.rebuild(lab, policy, programs, observations)[0]

    trial = types.ModuleType("detached_pc3")
    trial.__file__ = str(ROOT / name)
    require(not {"run", "pair", "policy", trial.__name__}.intersection(sys.modules), "import conflict")
    sys.modules["policy"] = SimpleNamespace(effect=policy.effect, combine=combine or reask,
                                            compare=policy.compare)
    sys.modules[trial.__name__] = trial
    exec(compile(raw, name, "exec"), vars(trial))
    require(Path(trial.pair.__file__).resolve() == pair_path, "wrong PC2")
    return trial


def continuation(pc, trial, lab, p):
    """Two second legs, then the four local continuations. No transfer of balances."""
    side = (0, 1)
    rows = [reached(p, i, False) for i in side]
    if not all(r and r["own"] and r["offer"] and r["start"] for r in rows):
        return None
    panel = trial.Panel(lab, p["seed"], ())
    old = [pc.packet((p["packets"][r["own"]],), "copy") for r in rows]

    def branches(extra):
        mid = [panel.execute(i, 1, 0, "combine", rows[i]["cash"] - extra, old[i], old[1-i])
               for i in side]
        again = [panel.leg(i, 2, c, "choose", mid[i], mid[1-i]) for i in side for c in side]
        return [panel.record["legs"][end.index] for end in mid + again]

    outputs = branches(0)
    reference = rows + [p["legs"][k] for pair in p["arms"]["joint"]["third"] for k in pair]
    keys = "side t change cash fees bills births steps stop left stock request move probe".split()
    differs = [(i, k) for i, (r, s) in enumerate(zip(outputs, reference, strict=True))
               for k in keys if r.get(k) != s.get(k)]
    count = sum(len(r["bills"]) for r in outputs)
    if any(r["steps"] != 90 for r in outputs[2:]):
        return count, differs, None
    margins = []
    for i in side:
        for c in side:
            path = (outputs[i], outputs[2 + 2*i + c])
            require(all(r["fees"] == ["build", "check", "channel"] for r in path), "tolls")
            tape = [pc.Cost(floor, flow, t == 0, False)
                    for leg in path for t, (floor, flow, _) in enumerate(leg["bills"])]
            need = pc.required(tape, pc.PRICE + 2*pc.CHECK)
            require(need is not None and need <= rows[i]["cash"], "initial funds")
            margins.append(rows[i]["cash"] - need)
    limit = min(margins)
    require(all(r["steps"] == 90 for r in branches(limit)[2:]), "insufficient at boundary")
    require(any(r["steps"] < 90 for r in branches(limit+1)[2:]), "survived above boundary")
    return count, differs, limit


def handoff():
    pc, lab, policy = frozen_code()
    ask_again.verify_spec()
    trial = restricted_trial(policy)
    raw = subprocess.check_output(["git", "show", PC3 + ":" + LEDGER], cwd=ROOT)
    require(hashlib.sha256(raw).hexdigest() == DIGEST, "ledger")
    kept, missed, margins, count = [], [], {}, 0
    for seed, line in zip(SEEDS, raw.splitlines(), strict=True):
        record = json.loads(line)
        require(seed == record["seed"], "seed")
        report = continuation(pc, trial, lab, record)
        if report is None:
            continue
        size, difference, limit = report
        kept.append(seed)
        count += size
        if difference:
            missed.append((seed, difference))
        if limit is not None:
            margins[seed] = limit
    print("pairs", len(kept), "matched integer rows checked", count, "differences", missed)
    print("all continued, per-person margins", margins)
    require(len(kept) == 18 and not missed, "detached handoff failed")


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description="Recheck PC3 paid predictions")
    cli.add_argument("--calls", action="store_true", help="replace packets by callable evaluators")
    cli.add_argument("--handoff", action="store_true", help="detach old programs and continue")
    opts = cli.parse_args()
    if opts.handoff:
        handoff()
    if opts.calls or not opts.handoff:
        run(opts.calls)
