"""Replay a small allocation against the definitions in take.wenz."""
from __future__ import annotations

import argparse
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
WEN = os.environ.get("WEN_M0", HERE.parents[1] / "target/debug/wen_m0")


def assignments(pile, word, keep=(), missing=()):
    """Independent oracle. Compare positions in a tuple, without a stock machine."""
    for ids in product(range(len(pile)), repeat=len(word)):
        if all(t not in missing and word[i] in pile[t] and
               (i + 1 in keep or t not in ids[i + 1:]) for i, t in enumerate(ids)):
            used = {t for step, t in enumerate(ids, 1) if step not in keep}
            yield ids, set(range(len(pile))).difference(used, missing)


def num(i):
    return "(数继 " * i + "数零" + ")" * i


def predicate(indices):
    tests = "假然"
    for t in indices:
        tests = f"(然或 (数判同 x {num(t)}) {tests})"
    return f"(函 ([x : 数]) {tests})"


def path(steps):
    result = steps[-1]
    for step in reversed(steps[:-1]):
        result = f"(数续 {step} {result})"
    return result


def check(name, term, expected):
    answer = "真然" if expected else "假然"
    return (f"(出 律 藏 {name} (理) () : ((@ 同 1) 然否 {term} {answer}) :=\n"
            f"  ((@ 同反 1) 然否 {answer}))")


def ending(route, n, left):
    requirement = "真然"
    for i in range(n):
        has = f"(余 {num(i)})"
        test = has if i in left else f"(然反 {has})"
        requirement = f"(然合 {test} {requirement})"
    return f"({route} 初堆 (函 ([余 : (票堆 数 然否)]) {requirement}))"


def emit(pile, word, keep=(), missing=()):
    """Emit all allowed allocations and all possible final stocks as native checks."""
    n = len(pile)
    if (n > 3 or any(not t or set(t) - set("ABC") for t in pile)
            or not 1 <= len(word) <= 3 or set(word) - set("ABC")
            or set(keep) - set(range(1, len(word) + 1)) or set(missing) - set(range(n))):
        raise ValueError("至多三张票，每张列出能用的人（A、B、C）。请求一至三次。请核对票号与步号。")
    possible = dict(assignments(pile, word, keep, missing))
    lines = ["(子 TAKE-EXAMPLE"]
    ids = range(n)
    for person in "ABC":
        qualifies = predicate(i for i, t in enumerate(pile) if person in t)
        lines.append(f"(出 用 透 供{person} (理) () : (箭 数 然否) := {qualifies})")
    stock = predicate(i for i in ids if i not in missing)
    lines.append(f"(出 用 透 初堆 (理) () : (票堆 数 然否) := {stock})")

    def route(pinned=None):
        steps = []
        for k, person in enumerate(word):
            op = "数借" if k + 1 in keep else "数取"
            predicate_name = f"供{person}"
            if pinned is not None:
                predicate_name = (f"(函 ([x : 数]) (然合 (供{person} x) "
                                  f"(数判同 x {num(pinned[k])})))")
            steps.append(f"({op} {num(n)} {predicate_name})")
        return path(steps)

    lines.append(f"(出 用 透 这次分法 (理) () : 数路 := {route()})")
    lines.append(check("整串", "(数可 这次分法 初堆)", bool(possible)))
    # Check the remainder *of this assignment*. Permuting final states among
    # paths would escape a test of the set of reachable remainders alone.
    for chosen in product(ids, repeat=len(word)):
        name = "按号" + "".join(map(str, chosen))
        if chosen in possible:
            lines.append(check(name, ending(route(chosen), n, possible[chosen]), True))
        else:
            lines.append(check(name, f"(数可 {route(chosen)} 初堆)", False))
    for flags in product((False, True), repeat=n):
        left = {i for i in ids if flags[i]}
        name = "余堆" + "".join(map(str, sorted(left)))
        lines.append(check(name, ending("这次分法", n, left), left in possible.values()))
    # The two follow-up questions always use the original one-use rule.
    a, b = (f"(数取 {num(n)} 供{c})" for c in "AB")
    alone = all(any(assignments(pile, c, missing=missing)) for c in "AB")
    conflict = alone and not any(assignments(pile, "AB", missing=missing))
    shared = any(i not in missing and "A" in t and "B" in t for i, t in enumerate(pile))
    lines.append(check("各一相争", f"(数争 {a} {num(1)} {b} {num(1)} 初堆)", conflict))
    lines.append(check("两人同票", f"(数同票 {num(n)} {a} {b} 初堆)", shared))
    return "\n".join([*lines, ")", ""]), possible, conflict, shared


def verify(source, item="整串"):
    result = subprocess.run(
        [WEN, "explain", "--wenz", HERE / "take.wenz", "--wenz", "/dev/stdin", "--item", item,
         "--split", "0", "--json"], input=source, text=True, capture_output=True, timeout=90)
    if result.returncode:
        raise RuntimeError(result.stderr.strip())
    report = json.loads(result.stdout)
    if (report["item"] != item or not report["pure_li"]
            or report["source"]["sha256_hex"] != sha256(source.encode()).hexdigest()):
        raise RuntimeError("核验的项目或来源有误。")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="逐一核对整串请求、每种选票与可能的余堆。")
    parser.add_argument("pile", nargs="*", help="各票适用的人，例如 AB AC BC，票号从 0 起")
    parser.add_argument("--word", default="ABC", help="按顺序请求一至三次，默认 ABC")
    parser.add_argument("--keep", type=int, nargs="+", default=(), help="借还的步号，从 1 起")
    parser.add_argument("--missing", type=int, nargs="+", default=(), help="最初已经用掉的票号")
    parser.add_argument("--native", action="store_true", help="只输出供 take.wenz 后载入的原生稿")
    args = parser.parse_args()
    try:
        source, runs, conflict, shared = emit(args.pile, args.word, args.keep, args.missing)
        if args.native:
            print(source, end="")
        else:
            verify(source)
            print("请求", args.word, "可行分法", len(runs), "种（票号从 0 起）")
            for chosen, left in runs.items():
                print("取", *chosen, "余", sorted(left))
            print("另从初堆问 A、B，逐次扣票。同票", int(shared), "各取一张相争", int(conflict))
    except (ValueError, RuntimeError, OSError, subprocess.TimeoutExpired) as error:
        parser.error(str(error))
