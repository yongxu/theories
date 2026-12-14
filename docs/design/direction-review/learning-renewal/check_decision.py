"""交班时自己选，2026-12-13，在算留一结果、读取第二组来比较 J/C 以前固定。

事后问题。原 32 对的 J、C 交叉分工和逐对结果已经看过。另一组取 148c9d4bce
已发表的第二批 32 对。已知该组 J 读满八份和停问各完成 12、15 对，读五份
也有 15 对，知道若干失败和新增者。尚未用这批人比较 J 和 C。两组分别报，
都是旧合成记录的复算。没有新种子，不作为盲验或改判原作的依据。

不让接手人知道身份、种子、角度、整批成本、正确答案、未来或对方样本。
限第 30 批付清费用、两边都交出非零项、各自确实试读了 24 份的配对。
其余没有两份可以合成，按原 J 照旧。两组都逐对列出，分母各 32。
J 沿用原规则。C 按 check_choice.py 把本地两份旧答的和、差分别除以根号二，
各当作目标拟合，比较实际带噪反馈，平局取加。每方单独做留一比较，每轮
在 23 份上从头生成 J 和 C，包括 C 的选择，给没用过的那份评分。合计 24
次带噪平方误差，C 严格较低才选 C。然后按已选办法在全部 24 份上重新生成。
另查不留出，直接用自己的 24 份训练误差选的结果，平局同样取 J。没有额外
环境样本，保留全部原先费用。额外内算未定价。两组统一使用已经给定的第 60
批付费停问。只从第 30 批这次实际付得起、实际更新过的包接下去。

按同一前史比较留一、训练误差、统一 J、统一 C 和外部固定两种左右搭配；
逐对知道事后成败再选分工作上界。原组预期留一能挑出三处例外需要的分工，
达到 18 对，至少不能损害任何原 J 能完成的个人后续。第二组预期留一严格
超过统一 J 且每个人原本能完成的后续都保住。另分别问是否严格超过不留出。
哪一方、换与不换、何处失去或新得均留下。若失败，不在同一材料调参、换阈值
或改候选。若通过，也只说明这个比较器及给定两种候选在这里够用。
"""
import hashlib
import json
from pathlib import Path

from check_choice import SIDES, PAIRS, options
from check_reuse import frozen_code, restricted_trial, require
from check_transfer import inputs, retrieve, BASE, PREVIEW

SPEC = "4eb56b567ff7fb24afd44fa5770352c7da22885a6ea41693baf29645b353914d"
ROUTES = ("JJ", "CC", "JC", "CJ")
RULES = ROUTES + ("leave", "train")


def fitted(lab, policy, own, offered, sample):
    """Both candidate generation and the sign decision see only this sample."""
    j = policy.combine(lab, own, offered, sample)
    menu = options(lab, policy, own, offered, [x for x, _ in sample])
    c = menu[policy.compare(lab, *menu, sample)[0]]
    require(j and c, "unavailable candidate")
    return j, c


def decide(lab, policy, own, offered, pilot):
    require(len(pilot) == 24, "paid pilot")
    held = [[], []]
    for k, (x, y) in enumerate(pilot):
        forecasts = fitted(lab, policy, own, offered, pilot[:k] + pilot[k+1:])
        for i, q in enumerate(forecasts):
            held[i].append((y - policy.effect(lab, q, x))**2)
    full = fitted(lab, policy, own, offered, pilot)
    train = [sum((y - policy.effect(lab, q, x))**2 for x, y in pilot) for q in full]
    return full, (tuple(map(sum, held)), tuple(train))


def recorded(case, i, c):
    end = case["endings"][i][c]
    if end is None:
        return case["middle"][i]
    n, m = end["auto"] or (1, 0)
    return end["books"][n][m]


def assess(pc, lab, policy, trial, preview, cls, case, audit=None):
    seed = case["seed"]
    refs = [recorded(case, i, c) for i, c in PAIRS]
    rows = case["middle"]
    if not all(r.get("own") and r.get("offer") and r.get("probe") == 24 and
               all(case["packets"][r[k]][2] for k in ("own", "offer")) for r in rows):
        print(seed, "unchanged", *(r["steps"] for r in refs))
        return {name: tuple(r["steps"] for r in refs) for name in RULES}

    panel = cls(lab, seed, ())
    panel.cap = None
    legs = panel.record["legs"]
    votes, mid = [], {}
    old = [pc.packet((case["packets"][r["own"]],), "copy") for r in rows]
    for i, row in enumerate(rows):
        require(row["t"] == 30 and row["side"] == i and row["offer"] == rows[1-i]["own"] and
                row["cash"] == case["first"][i]["left"] and
                row["fees"] == ["build", "check", "channel"], "unpaid history")
        for method in "JC":
            def calibrate(lib, own, offered, pilot):
                if method == "J":
                    candidates, losses = decide(lib, policy, own, offered, pilot)
                    votes.append((losses, trial.token(candidates[1])))
                    return candidates[0]
                return fitted(lib, policy, own, offered, pilot)[1]
            trial.policy.combine = calibrate
            end = panel.execute(i, 1, 0, "combine", row["cash"], old[i], old[1-i])
            mid[i,method] = end
            observed = legs[end.index]
            require(observed == row if method == "J" else observed["start"] == votes[i][1],
                    "different actual refit")
    pick = ["".join("C" if score[k][1] < score[k][0] else "J" for score, _ in votes)
            for k in SIDES]

    # All four fixed assignments share the same already paid local decisions.
    # Each branch draws the actual new packets and cash, then stops as in preview.
    results, paths = {}, {}
    for route in ROUTES:
        steps = []
        for k, (i, c) in enumerate(PAIRS):
            prev, peer = mid[i,route[i]], mid[1-i,route[1-i]]
            end = panel.leg(i, 2, c, "choose", prev, peer)
            row = legs[end.index]
            if audit is not None and route == pick[0]:
                paths[i,c] = legs[prev.index], row
            if audit is not None and seed == 1264328 and (i, c) == (0, 1):
                funds = row["cash"] - 792000
                after = min(pc.CAP, max(0, funds + row["bills"][0][1]))
                print("handoff 1264328L1", route, row["own"][:10], row["offer"][:10],
                      "read/move", row["probe"], row["move"], "funds/need60", funds,
                      row["bills"][0][0], "funds/need61", after, row["bills"][1][0], row["steps"])
            if route == "JJ":
                require(preview.forced_book(row) == preview.forced_book(refs[k]), "wrong continuation")
                frozen = case["endings"][i][c]
                if frozen and frozen["auto"]:
                    n, m = frozen["auto"]
                    require((n, m) == (row["probe"], row["move"]) and
                            row["observed"] == frozen["observed"][:n], "wrong decision")
            steps.append(row["steps"])
        results[route] = tuple(steps)
    print(seed, *pick, "leave/train C minus J",
          *(f"{b-a:+.8f}" for scores, _ in votes for a, b in scores),
          "steps", *(f"{name}={v}" for name, v in results.items()))
    results.update(leave=results[pick[0]], train=results[pick[1]])
    if audit is not None:
        permitted = tuple(name for name in ROUTES if min(results[name]) == 90)
        audit[seed] = (votes, permitted, paths, min(results["leave"]) == 90)
    return results


def summarize(first, cases):
    require(len(cases) == 32, "panel")
    def retained(name):
        return {str(s) + "LR"[i] + str(c) for s, r in cases.items()
                for k, (i, c) in enumerate(PAIRS) if r[name][k] == 90}
    def both(name):
        return {s for s, r in cases.items() if min(r[name]) == 90}
    baseline = retained("JJ")
    require((len(both("JJ")), len(baseline)) == ((17, 71) if first == 1263301 else (15, 65)),
            "original totals")
    for rule in RULES:
        wins = retained(rule)
        people = {x[:-1] for x in wins if x[:-1]+"0" in wins and x[:-1]+"1" in wins}
        print(first, rule, "pairs", len(both(rule)), "people", len(people),
              "local futures", len(wins), "lost", sorted(baseline - wins),
              "gained", sorted(wins - baseline))
    print(first, "best per pair", len(set.union(*(both(route) for route in ROUTES))))
    target = len(both("leave")) == 18 if first == 1263301 else len(both("leave")) > len(both("JJ"))
    print(first, "pair prediction", target, "protected", baseline <= retained("leave"),
          "beats train", len(both("leave")) > len(both("train")))


def extra_room(pc, path):
    """Preserve both deliveries and every actually completed local future.
    The t=30 fee is a single charge per person, not one charge per branch."""
    cash = path[0]["cash"]
    require(all(r["fees"] == ["build", "check", "channel"] and r["stop"] == "paid" and
                len(r["bills"]) == 30 for r in path), "incomplete path")
    tape = [pc.Cost(g, f, k == 0, False) for r in path for k, (g, f, _) in enumerate(r["bills"])]
    needed = pc.required(tape, pc.PRICE + 2*pc.CHECK)
    require(needed is not None and needed <= cash, "base cannot pay")
    def affordable(balance):
        for r in path:
            balance -= 792000
            for gate, flow, _ in r["bills"]:
                if balance < gate:
                    return False
                balance = max(0, min(3300000, balance + flow))
        return True
    require(affordable(needed) and not affordable(needed-1), "extra fee boundary")
    return cash - needed


def audit_order(pc, cases):
    """Retrospective. Use the full unrounded score differences and all four outcomes."""
    def forced(seed, side, action):
        votes, feasible, _, _ = cases[seed]
        require(feasible and all(p[side] == action for p in feasible), "not forced")
        return tuple(c-j for j,c in votes[side][0])

    cuts = [((1263330, 1), (1263330, 0)), ((1263304, 1), (1264331, 0))]
    previous = set()
    for low, high in cuts:
        seeds = {low[0], high[0]}
        require(previous.isdisjoint(seeds), "reused a conflict")
        previous.update(seeds)
        x, y = forced(*low, "J"), forced(*high, "C")
        require(all(a < b for a,b in zip(x, y, strict=True)), "no domination")
        print("forced J below forced C", low, x, high, y)
    upper = sum(bool(r[1]) for r in cases.values()) - len(cuts)
    reached = sum(r[3] for r in cases.values())
    print("common monotone bound", upper, "attained", reached)
    require(upper == reached == 33, "loose bound")
    for first in (1263301, 1264301):
        margins = []
        for seed, (_, _, paths, _) in cases.items():
            if not first <= seed < first+32:
                continue
            for (i,c), (mid, end) in paths.items():
                name = str(seed) + "LR"[i]
                if c == 0:
                    margins.append((extra_room(pc, (mid,)), name+"-delivery"))
                if end["steps"] == 90:
                    margins.append((extra_room(pc, (mid, end)), name+str(c)))
        print(first, "paid positions", sum("delivery" in t for x,t in margins),
              "lowest extra prices", sorted(margins)[:4],
              "new future", [m for m in margins if m[1] == "1264328L1"])


def charge_at_handoff(pc, lab, policy, trial, cls, rows):
    """Run the actual leave-one-out policy inside the paid callback at both
    bottlenecks. These receipts are retrospective, never sent to decide."""
    def select(lib, own, incoming, pilot):
        fitted_pair, (held, _) = decide(lib, policy, own, incoming, pilot)
        return fitted_pair[int(held[1] < held[0])]
    trial.policy.combine = select
    checks = {1263318: (28709, 3), 1264321: (1468, 2), 1264328: (1468, None)}
    for seed, (limit, lost) in checks.items():
        rec = rows[seed]
        old = [pc.packet((rec["packets"][r["own"]],), "copy") for r in rec["middle"]]
        panel = cls(lab, seed, ())
        panel.cap = None
        for extra in (0, limit, limit+1):
            second = [panel.execute(i, 1, 0, "combine", rec["middle"][i]["cash"]-extra,
                                    old[i], old[1-i]) for i in SIDES]
            require(all(end.paid for end in second), "delivery lost")
            steps = []
            for i, c in PAIRS:
                e = panel.execute(i, 2, c, "choose", second[i].cash,
                                  second[i].packet, second[1-i].packet)
                steps.append(panel.record["legs"][e.index]["steps"])
            stops = [k for k, count in enumerate(steps) if count < 90]
            require(stops == ([lost] if lost is not None and extra > limit else []), "unexpected stop")
            print("fresh execution", seed, "extra", extra, "steps", *steps)


def run(audit=False, boundary=False):
    spec = Path(__file__).read_bytes().split(b'import hashlib', 1)[0]
    require(hashlib.sha256(spec).hexdigest() == SPEC, "decision spec")
    pc, lab, policy = frozen_code()
    trial = restricted_trial(policy, policy.combine)
    preview, cls, _, _ = inputs(trial)
    raw = retrieve(PREVIEW, BASE + "ledger.jsonl",
                   "d7ebf70a7ea5fa6b0ce3d778016f40b3067b36d94476be0a152a52f855121996")
    if boundary:
        return charge_at_handoff(pc, lab, policy, trial, cls, {r["seed"]: r for r in map(json.loads, raw.splitlines())})
    lines = iter(raw.splitlines())
    receipts = {} if audit else None
    for first in (1263301, 1264301):
        cases = {}
        for seed in range(first, first+32):
            case = json.loads(next(lines))
            require(seed == case["seed"], "seed")
            cases[seed] = assess(pc, lab, policy, trial, preview, cls, case, receipts)
        summarize(first, cases)
    require(next(lines, None) is None, "extra start")
    if audit:
        audit_order(pc, receipts)


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description="Compare locally fitted policies on two recorded panels")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--audit", action="store_true", help="include retrospective conflict and fee checks")
    mode.add_argument("--boundary", action="store_true", help="repeat the paid policy at the price limits")
    run(**vars(cli.parse_args()))
