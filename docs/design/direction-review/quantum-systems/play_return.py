"""精确列出每串纸条的概率。试运行 python3 -B play_return.py 东 同 北"""

import sys
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


DIRECTIONS = {"东": (1, 0), "北": (0, 1), "西": (-1, 0), "南": (0, -1)}
SIGNS = (1, -1)


def kernel(q, h, direction):
    """q = 5c. The two tables differ only in the report/switch correlation."""
    x, y = direction
    for r, s in product(SIGNS, repeat=2):
        yield r, s, F(5 + 4 * r * h * x + 3 * s * h * y + q * r * s, 20)


def run(q, plan):
    states = {((), 1): F(1)}
    for action in plan:
        following = defaultdict(F)
        for (trail, h), mass in states.items():
            if action in DIRECTIONS:
                direction = DIRECTIONS[action]
            else:
                direction = (trail[-1] if action == "同" else -trail[-1], 0)
            for r, s, p in kernel(q, h, direction):
                following[trail + (r,), s] += mass * p
        states = following
    visible = defaultdict(F)
    for (trail, _), mass in states.items():
        visible[trail] += mass
    return visible


def positive(law, index):
    return sum(p for trail, p in law.items() if trail[index] == 1)


def check():
    if not __debug__:
        raise SystemExit("请去掉 -O 再核算。")
    for q, h, direction in product((0, 1), SIGNS, DIRECTIONS.values()):
        weights = [p for _, _, p in kernel(q, h, direction)]
        assert min(weights) >= 0 and sum(weights) == 1
    for first in DIRECTIONS:
        for second in (*DIRECTIONS, "同", "反"):
            a, b = (run(q, first + second) for q in (0, 1))
            assert sum(a.values()) == sum(b.values()) == 1
            assert positive(a, 0) == positive(b, 0)
            if second in DIRECTIONS:
                assert positive(a, 1) == positive(b, 1)
            else:
                assert positive(a, 1) == F(1, 2)
                assert positive(b, 1) == (F(29, 50) if second == "同" else F(21, 50))
    print("核算通过。16 种固定接法逐张同率，8 种随纸条接法符合预期，概率均非负且归一。")
    for q, expected in enumerate((F(9, 100), F(-11, 100))):
        east, west, north = (run(q, j + "东")[1, -1] for j in "东西北")
        gap = 3 * west + 3 * north - east
        assert gap == expected
        print(f"c = {F(q, 5)}    先正后负    3 × {west} + 3 × {north} − {east} = {gap}")


def table(title, rows):
    width = max(8, *(len(str(p)) for _, a, b in rows for p in (a, b)))
    print(f"\n{title}    {'c = 0':>{width}}  {'c = 1/5':>{width}}")
    for name, a, b in rows:
        print(f"{name:<12}{str(a):>{width}}  {str(b):>{width}}")


def play(plan):
    if not plan or plan[0] not in DIRECTIONS or any(c not in "东南西北同反" for c in plan):
        raise SystemExit("首轮请选东、北、西、南，后续也可选同或反。例如 东 同 北。")
    if len(plan) > 8:
        raise SystemExit("每加一轮，纸条串数翻倍。为完整列出每串概率，演示限 8 轮（256 串）。")
    print("接法  " + " → ".join(plan))
    print("同按上一张纸条送方向（+ 送东，- 送西），反则对调。")
    a, b = (run(q, plan) for q in (0, 1))
    table("每轮正率", [(i + 1, positive(a, i), positive(b, i)) for i in range(len(plan))])
    table("纸条全串", [("".join("+" if r == 1 else "-" for r in t), a[t], b[t]) for t in a])


if __name__ == "__main__":
    args = sys.argv[1:]
    if args == ["--check"]:
        check()
    else:
        play("".join(args) if args else "东同")
        if not args:
            print("\n把第二字换成东、北或反，看看哪一张纸条的正率变了。")
