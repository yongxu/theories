"""精确列出每串纸条的概率。试运行 python3 -B play_return.py 东 同 北"""

import sys
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from typing import NamedTuple


DIRECTIONS = {"东": (1, 0), "北": (0, 1), "西": (-1, 0), "南": (0, -1)}
SIGNS = (1, -1)


class Device(NamedTuple):
    a5: int  # 5a, with b fixed at 3/5
    c5: int  # 5c
    flip: F = F(0)  # initial flip only


PAPER = (Device(4, 0), Device(4, 1))
SWITCH = (Device(1, 2), Device(2, 1, F(1, 4)))


def kernel(device, h, direction):
    x, y = direction
    for r, s in product(SIGNS, repeat=2):
        yield r, s, F(5 + device.a5 * r * h * x + 3 * s * h * y + device.c5 * r * s, 20)


def run(device, plan, idle=None):
    states = {((), 1): 1 - device.flip, ((), -1): device.flip}
    for action in plan:
        following = defaultdict(F)
        for (trail, h), mass in states.items():
            if action == "等":
                down, up = idle
                flip = down if h == 1 else up
                following[trail, h] += mass * (1 - flip)
                following[trail, -h] += mass * flip
                continue
            if action in DIRECTIONS:
                direction = DIRECTIONS[action]
            else:
                direction = (trail[-1] if action == "同" else -trail[-1], 0)
            for r, s, p in kernel(device, h, direction):
                following[trail + (r,), s] += mass * p
        states = following
    visible = defaultdict(F)
    for (trail, _), mass in states.items():
        visible[trail] += mass
    return visible, {trail: mass for (trail, h), mass in states.items() if h == 1}


def positive(law, index):
    return sum(p for trail, p in law.items() if trail[index] == 1)


def waiting():
    """North then east. Only the second paper counts, without postselection."""
    for name, rates in (("对称", (F(1, 4), F(1, 4))), ("偏正", (F(0), F(1, 2)))):
        for plan in ("北东", "北等东"):
            a, b = (positive(run(d, plan, rates)[0], 1) for d in SWITCH)
            yield name, plan, a, b


def check():
    if not __debug__:
        raise SystemExit("请去掉 -O 再核算。")
    for device, h, direction in product(PAPER + SWITCH, SIGNS, DIRECTIONS.values()):
        weights = [p for _, _, p in kernel(device, h, direction)]
        assert min(weights) >= 0 and sum(weights) == 1
    for first in DIRECTIONS:
        for second in (*DIRECTIONS, "同", "反"):
            a, b = (run(device, first + second)[0] for device in PAPER)
            assert sum(a.values()) == sum(b.values()) == 1
            assert positive(a, 0) == positive(b, 0)
            if second in DIRECTIONS:
                assert positive(a, 1) == positive(b, 1)
            else:
                assert positive(a, 1) == F(1, 2)
                assert positive(b, 1) == (F(29, 50) if second == "同" else F(21, 50))
            original, encoded = (run(device, first + second)[0] for device in SWITCH)
            assert original == encoded
    print("核算通过。16 种固定接法逐张同率，8 种随纸条接法符合预期，概率均非负且归一。")
    for device, expected in zip(PAPER, (F(9, 100), F(-11, 100))):
        east, west, north = (run(device, j + "东")[0][1, -1] for j in "东西北")
        gap = 3 * west + 3 * north - east
        assert gap == expected
        print(f"c = {F(device.c5, 5)}    先正后负    3 × {west} + 3 × {north} − {east} = {gap}")
    assert tuple(sum(run(d, "北")[1].values()) for d in SWITCH) == (F(4, 5), F(13, 20))
    original, encoded = (run(d, "北同")[1] for d in SWITCH)
    assert sum(original.values()) == sum(encoded.values()) == F(1, 2)
    assert (original[1, 1], encoded[1, 1]) == (F(1, 5), F(7, 40))
    print("换编码后 24 种接法的纸条串同分布。只送北一次，末开关为正的概率分别为 4/5 和 13/20。")
    assert [(a, b) for _, _, a, b in waiting()] == [
        (F(14, 25), F(14, 25)), (F(53, 100), F(53, 100)),
        (F(14, 25), F(14, 25)), (F(29, 50), F(63, 100)),
    ]
    print("北后送东的两种空拍对照通过。")


def table(title, rows, names):
    width = max(8, *(len(str(p)) for _, a, b in rows for p in (a, b)))
    print(f"\n{title}    {names[0]:>{width}}  {names[1]:>{width}}")
    for name, a, b in rows:
        print(f"{name:<12}{str(a):>{width}}  {str(b):>{width}}")


def play(plan, switch=False):
    if not plan or plan[0] not in DIRECTIONS or any(c not in "东南西北同反" for c in plan):
        raise SystemExit("首轮请选东、北、西、南，后续也可选同或反。例如 东 同 北。")
    if len(plan) > 8:
        raise SystemExit("每加一轮，纸条串数翻倍。为完整列出每串概率，演示限 8 轮（256 串）。")
    print("接法  " + " → ".join(plan))
    print("同按上一张纸条送方向（+ 送东，- 送西），反则对调。")
    if switch:
        print("换一对装置。A 为原表，B 为随机编码。最后一访后再查看各自的开关。")
    names = ("A", "B") if switch else ("c = 0", "c = 1/5")
    (a, sa), (b, sb) = (run(device, plan) for device in (SWITCH if switch else PAPER))
    table("每轮正率", [(i + 1, positive(a, i), positive(b, i)) for i in range(len(plan))], names)
    labels = {t: "".join("+" if r == 1 else "-" for r in t) for t in a}
    table("纸条全串", [(labels[t], a[t], b[t]) for t in a], names)
    if switch:
        print(f"\n开关为正    A {sum(sa.values())}    B {sum(sb.values())}")
        print("同时拿到该纸条串且末开关为正的概率如下。")
        table("联合概率", [(labels[t], sa[t], sb[t]) for t in a], names)


if __name__ == "__main__":
    args = sys.argv[1:]
    if args == ["--check"]:
        check()
    elif args == ["--wait"]:
        print("只数第二张报正。对称时两向各以 1/4 翻转，偏正时只有负以 1/2 转正。")
        for name, plan, a, b in waiting():
            print(f"{name}  {plan}    原表 {a}    编码表 {b}    差 {b - a}")
    elif args[:1] == ["--switch"]:
        play("".join(args[1:]) or "北", switch=True)
    else:
        play("".join(args) if args else "东同")
        if not args:
            print("\n把第二字换成东、北或反，看看哪一张纸条的正率变了。")
