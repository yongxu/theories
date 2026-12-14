"""把已发表的停问办法接回第 30 批。2026-12-13，原组事后分析。

已知第 30 批原合成 J 用第 60 批固定八份时完成 15 对，改用认知线停问时
完成 17 对，其中 1263330 右方能继续。也已知双候选 C 配固定八份的结果。
只拿这 18 对。前两代执行到第 59 批，按实际结余和实交包接续。第 60 批直接
用 148c9d4bce 固定的 variant 和 stop。J 的原账和停问账都需先核对一致。
另查同一对双方采用不同办法的两个反事实，不交给当事人事后选择。不得根据
观察结果为任何人挑角色、改停问阈值、试读数、价格或后续。

检查固定八份下三失一得是否在同一停问办法下仍然发生。预计 1263330 右不再
是 C 独有的成功，另外三处中至少一处在 C 下仍失去原来机会。另以任意实系数、
事先知道后续、可任挑 1 至 8 份长度的有利价格再查。预计至少有一处缺口
即使如此也留着。某方向组合在这种宽待下够用，不代表有当地办法能做成。
对两种统一办法、两种混合搭配均逐对逐人留数。不读新组作新比较。
"""
import hashlib
import json
import linecache
from pathlib import Path
import subprocess
from types import SimpleNamespace

from check_choice import SIDES, PAIRS, options
from check_gain import allowances, verify_shortfall
from check_reuse import ROOT, LEDGER, PC3, DIGEST, SEEDS, frozen_code, reached, require, restricted_trial

PREVIEW = "148c9d4bce15ad74dd7fa56242246a6d7d273d10"
BASE = "empirical/synthetic/inquiry-inheritance/preview/"


def retrieve(commit, path, digest):
    raw = subprocess.check_output(["git", "show", commit + ":" + path], cwd=ROOT)
    require(hashlib.sha256(raw).hexdigest() == digest, path)
    return raw


def inputs(trial):
    # inspect.getsource in the original variant() needs the pinned class source.
    name = LEDGER.rsplit("/", 1)[0] + "/trial.py"
    src = retrieve(PC3, name, "ffc28cc8385924f2aeb96b83bfe88995d6ec83351ae2e486793f95e8f875f488")
    linecache.cache[trial.__file__] = (len(src), None, src.decode().splitlines(True), trial.__file__)
    raw = retrieve(PREVIEW, BASE + "preview.py",
                   "38c60c0a84e8f88c04e67a76f08dddcb0dc710793ab759256cf575ac3aae1fa5")
    env = dict(__file__=str(ROOT / BASE / "preview.py"), __name__="stopping")
    exec(compile(raw, env["__file__"], "exec"), env)
    preview = SimpleNamespace(**env)
    old = retrieve(PC3, LEDGER, DIGEST)
    trace = retrieve(PREVIEW, BASE + "ledger.jsonl",
                     "d7ebf70a7ea5fa6b0ce3d778016f40b3067b36d94476be0a152a52f855121996")
    return preview, preview.variant(trial), old.splitlines(), trace.splitlines()[:len(SEEDS)]


def fork_receipt(seed, pair, i, c, row):
    """Which information changes the switch? The winner never sees this audit."""
    card = row["observed"]
    require(len(card) == row["probe"] == len(row["evidence"]) and
            card == row["evidence"], "different selection evidence")
    costs = [sum((e[0] - e[k])**2 for e in card) for k in (1, 2)]
    require(row["move"] == int(costs[1] < costs[0]), "ranking")
    require(row["fees"] == ["build", "check", "channel"], "charges")
    print("evidence", seed, pair, "LR"[i], c, "packet", row["own"][:10], row["offer"][:10],
          "n", len(card), "loss", *costs, "move", row["move"],
          "funds", row["cash"] - 792000, "charge", row["bills"][0][0], "steps", row["steps"])


def attempt(pc, lab, policy, trial, preview, cls, p, frozen, details=False):
    rows = [reached(p, i, False) for i in SIDES]
    if not all(r and r["own"] and r["offer"] and r["start"] for r in rows):
        return None
    panel = cls(lab, p["seed"], ())
    legs = panel.record["legs"]
    old = [pc.packet((p["packets"][r["own"]],), "copy") for r in rows]
    cash = [r["cash"] for r in rows]
    menus, original, mid = [], [], {}

    def local(lib, own, other, pilot):
        menu = options(lib, policy, own, other, [x for x, _ in pilot])
        menus.append(menu)
        return menu[policy.compare(lib, *menu, pilot)[0]]

    for i in SIDES:
        for label, method in (("J", policy.combine), ("C", local)):
            trial.policy.combine = method
            end = panel.execute(i, 1, 0, "combine", cash[i], old[i], old[1-i])
            if label == "J":
                require(legs[end.index] == rows[i] == frozen["middle"][i], "wrong starting history")
                original.append([(p["packets"][rows[i]["start"]],)])
            mid[i,label] = end

    results, views = {}, {}
    for a, b in PAIRS:
        pair = "JC"[a] + "JC"[b]
        for cap in (8, None):
            panel.cap = cap
            steps, decisions = [], []
            for i, change in PAIRS:
                here, there = mid[i,pair[i]], mid[1-i,pair[1-i]]
                require(here.paid, "t=60 not reached")
                peer = there.packet if there.paid else ()
                end = panel.execute(i, 2, change, "choose", here.cash, here.packet, peer)
                row = legs[end.index]
                steps.append(row["steps"])
                decisions.append((row["probe"], row["move"]))
                # Same local history up to the arrival of the partner's packet.
                key = i, pair[i], change
                view = row["own"], row["cash"], [(y, u) for y, u, _ in row["observed"]]
                baseline = views.setdefault(key, view)
                require(baseline[:2] == view[:2] and baseline[2][:len(view[2])] == view[2],
                        "local past changed with the partner")
                if details and cap is None:
                    fork_receipt(p["seed"], pair, i, change, row)
                if pair == "JJ":
                    prior = frozen["endings"][i][change]
                    n, m = prior["fixed"][-1] if cap else prior["auto"]
                    require(decisions[-1] == (n, m) and row["observed"] == prior["observed"][:n] and
                            preview.forced_book(row) == prior["books"][n][m], "different stop result")
                    if cap:
                        k = p["arms"]["joint"]["third"][i][change]
                        require(preview.without_extra(row) == p["legs"][k], "original changed")
            results[pair,cap] = tuple(x == 90 for x in steps)
            print(p["seed"], pair, cap or "auto", *steps, *decisions)
    bounds = [allowances(pc, lab, policy, panel.blocks, cash, group, range(1, 9))
              for group in (original, menus)]
    for group, upper in zip((original, menus), bounds, strict=True):
        for i in SIDES:
            if upper[i+1] < 0:
                verify_shortfall(lab, panel.blocks, cash[i], group, i, -upper[i+1], range(1, 9))
    print("optimistic", p["seed"], "J", bounds[0], "C", bounds[1])
    return results, bounds


def run(seed=None):
    spec = Path(__file__).read_bytes().split(b'import hashlib', 1)[0]
    require(hashlib.sha256(spec).hexdigest() ==
            "53e950849995c1834af0e93eb98ab902f4f6e7e617e6a46be199ca07ca8b6de4", "transfer plan")
    pc, lab, policy = frozen_code()
    trial = restricted_trial(policy, policy.combine)
    preview, cls, old, trace = inputs(trial)
    records = {}
    for s, a, b in zip(SEEDS, old, trace, strict=True):
        p, q = json.loads(a), json.loads(b)
        require(s == p["seed"] == q["seed"], "order")
        if seed is not None and s != seed:
            continue
        result = attempt(pc, lab, policy, trial, preview, cls, p, q, seed is not None)
        if result is None:
            print(s, "ineligible")
        else:
            records[s] = result
    if seed is not None:
        return
    require(len(records) == 18, "coverage")

    def people(legs):
        return (all(legs), all(legs[:2]), all(legs[2:]))
    for mode in (8, None):
        for pair in ("JJ", "CC", "JC", "CJ"):
            outcomes = {s: people(r[pair,mode]) for s, (r, _) in records.items()}
            wins = {s for s, z in outcomes.items() if z[0]}
            losses, gains = [], []
            for s, z in outcomes.items():
                base = people(records[s][0]["JJ",mode])
                for i in SIDES:
                    if z[i+1] != base[i+1]:
                        (gains if z[i+1] else losses).append(str(s) + "LR"[i])
                if pair in ("JJ", "CC"):
                    bound = records[s][1][int(pair == "CC")]
                    require(all(not yes or x >= 0 for yes, x in zip(z, bound, strict=True)), "bad bound")
            print(mode or "auto", pair, "pairs", len(wins), "missed", sorted(set(records)-wins),
                  "people", sum(sum(z[1:]) for z in outcomes.values()), "lost", losses, "gained", gains)
    for i, label in enumerate(("J", "C")):
        print("any length ceiling", label, [s for s, (_, b) in records.items() if b[i][0] < 0])
    viable = {}
    for s, (r, _) in records.items():
        permitted = tuple(pair for (pair, cap), done in r.items() if cap is None and all(done))
        viable.setdefault(permitted, []).append(s)
    print("surviving assignments, actual stopping rule", viable)


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description="Recheck the two linked handoffs")
    cli.add_argument("--detail", type=int, choices=SEEDS, help="print one pair's paid comparison")
    run(cli.parse_args().detail)
