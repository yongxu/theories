"""追加的窄对照，2026-12-13。已知 PC3 全账和重问比较。尚未执行此对照。

问题仅及第 30 批双方成功交出旧项的 18 对。其他 14 对逐对列为不适用。
第 30 批仍先付费，以基础项做当地前 24 份。只在合成时更改真实反馈的用途。
给每位接手者同一对候选做法。对每个已见的 x 取 (本方旧答 ± 对方旧答)/√2
充当目标，把这批自算目标交给原合成器。两份候选随已学包和已见输入变化，
不读当地新残差。用原第 60 批比较器在实际的 24 份带噪残差上择一，平手取加。
在作出起始包的过程中，残差仅能经这一次二选一影响结果。其后复用原全批学习
和实际交接，不能把原账的第 60 批包塞回来。沿用原授权和账式，额外内算未计价。

逐对重算加加、加减、减加、减减四种第 30 批固定搭配及就地选。两人分别从
各自的实际后续接出换与不换，判定每个位置是否两种都做完，两人是否四种都完。
固定搭配中左右规定不同的一律只作外部对照，实际选择者不能读自己的角色。
给出事后逐对最优固定搭配的上界。跟原方法逐对、逐位置查保住、新得和损失，
保留越过第一道门槛以后仍停下的情形。不调整候选、角度、阈值、费率、试读数。
预计有人仅凭比较便能跟原方法一样走完，至少一对四种都完。但预计有原来走完
的配对，在两份候选中即使事后选最有利的搭配也做不到。预计固定全加、固定全减
的完成对数都比就地选少。三项分列，未达保留。只检验这套给定候选与原学习法。
不把成功当成两种选择在未知处境中足够，也不把失败当成学习新办法的必要性。
"""
import hashlib
import itertools
import json
import math
from pathlib import Path
import subprocess

from check_reuse import ROOT, LEDGER, PC3, DIGEST, SEEDS, frozen_code, reached, require, restricted_trial

SPEC = "78aca2a7217b893fed39b24dcc0ff64a8b687541a099659ec7232d2b847fd95f"
SIDES = (0, 1)
PAIRS = tuple(itertools.product(SIDES, repeat=2))


def options(lab, policy, own, other, xs):
    """The entire menu is built without access to any new feedback or role."""
    a = [policy.effect(lab, own, x) for x in xs]
    b = [policy.effect(lab, other, x) for x in xs]
    menu = []
    for sign in (1, -1):
        pseudo = [(x, (u + sign*v)/math.sqrt(2)) for x, u, v in zip(xs, a, b, strict=True)]
        menu.append(policy.combine(lab, own, other, pseudo))
    require(all(menu), "empty candidate")
    return menu


def outcome(legs):
    return tuple(all(r["steps"] == 90 for r in side) for side in legs)


def badge(bits):
    return "".join("+-"[i] for i in bits)


def run_pair(pc, lab, policy, trial, p):
    hand = [reached(p, i, False) for i in SIDES]
    if not all(r and r["own"] and r["offer"] and r["start"] for r in hand):
        return None
    panel = trial.Panel(lab, p["seed"], ())
    old = [pc.packet((p["packets"][r["own"]],), "copy") for r in hand]
    ballots, mid = [], {}
    for i, r in enumerate(hand):
        def local(lib, own, other, actual):
            choices = options(lib, policy, own, other, [x for x, _ in actual])
            win, card = policy.compare(lib, *choices, actual)
            require(len(card) == 24, "wrong pilot")
            ballots.append(win)
            return choices
        for pick in SIDES:
            # No t=60 result enters the menu or decision. Evaluate both
            # authorized t=30 possibilities on exactly the same PC3 batch.
            trial.policy.combine = lambda *args: local(*args)[pick]
            mid[i,pick] = panel.execute(i, 1, 0, "combine", r["cash"], old[i], old[1-i])
            entry = panel.record["legs"][mid[i,pick].index]
            require(entry["fees"] == r["fees"] and entry["probe"] == r["probe"] and
                    entry["bills"][0][2] == r["bills"][0][2] == 6, "payment mismatch")
        require(ballots[-1] == ballots[-2], "unstable choice")
    chosen = tuple(ballots[::2])
    ref = [[p["legs"][k] for k in pair] for pair in p["arms"]["joint"]["third"]]
    outcomes = {}
    for picks in PAIRS:
        paths = []
        for i in SIDES:
            here, there = mid[i,picks[i]], mid[1-i,picks[1-i]]
            ends = [panel.leg(i, 2, change, "choose", here, there) for change in SIDES]
            paths.append([panel.record["legs"][x.index] for x in ends])
        outcomes[badge(picks)] = outcome(paths)
        if chosen == picks:
            chosen_steps = tuple(r["steps"] for side in paths for r in side)
            chosen_first = tuple(panel.record["legs"][mid[i,picks[i]].index]["bills"][0][0]
                                 for i in SIDES)
    outcomes.update(local=outcomes[badge(chosen)], original=outcome(ref))
    print(p["seed"], badge(chosen), *(name + "=" + "".join(str(int(v)) for v in bits)
          for name, bits in outcomes.items()), "floors", *chosen_first, "ends", *chosen_steps)
    return outcomes


def run():
    spec = Path(__file__).read_bytes().split(b'import hashlib', 1)[0]
    require(hashlib.sha256(spec).hexdigest() == SPEC, "choice protocol")
    pc, lab, policy = frozen_code()
    trial = restricted_trial(policy)
    raw = subprocess.check_output(["git", "show", PC3 + ":" + LEDGER], cwd=ROOT)
    require(hashlib.sha256(raw).hexdigest() == DIGEST, "ledger")
    data = {}
    for seed, line in zip(SEEDS, raw.splitlines(), strict=True):
        row = json.loads(line)
        require(row["seed"] == seed, "order")
        out = run_pair(pc, lab, policy, trial, row)
        if out is None:
            print(seed, "ineligible")
        else:
            data[seed] = out
    require(len(data) == 18, "denominator")
    completed = {name: {seed for seed, row in data.items() if all(row[name])}
                 for name in next(iter(data.values()))}
    sides = {name: {str(seed) + "LR"[i] for seed, row in data.items() for i in SIDES if row[name][i]}
             for name in completed}
    completed["best"] = set.union(*(completed[badge(pair)] for pair in PAIRS))
    for unit, counts in (("pairs", completed), ("positions", sides)):
        original = counts["original"]
        for name, successes in counts.items():
            print(unit, name, len(successes), "kept", len(original & successes), "lost",
                  sorted(original - successes), "gained", sorted(successes - original))
    a, b = completed["original"], completed["local"]
    require(len(a) == 15 and b <= completed["best"], "comparability")
    print("retained", bool(a & b), "outside menu", bool(a - completed["best"]),
          "beats both constants", len(b) > max(len(completed[x]) for x in ("++", "--")))


if __name__ == "__main__":
    run()
