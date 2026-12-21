"""Replay the original conflict, then try learning from Wen's take/return actions."""
from __future__ import annotations

import argparse
from itertools import permutations, product
import sys

if __package__:
    from .collision import (Study, Outside, audit, compact, confirm, explain, guard_questions,
                            holds, language, learn, lesson, loosen)
    from .collision_native import emit, native
    from .inspect_reuse import Inquiry, fit, focused, display, tickets, has_a, a_or_bs
    from .take_replay import num, path, predicate
else:
    from collision import (Study, Outside, audit, compact, confirm, explain, guard_questions,
                           holds, language, learn, lesson, loosen)
    from collision_native import emit, native
    from inspect_reuse import Inquiry, fit, focused, display, tickets, has_a, a_or_bs
    from take_replay import num, path, predicate


def describe(word):
    def branch(need, bans):
        labels = [display((mask,)) if mask else "任意" for mask in need]
        groups = ["、".join(str(i+1) for i in g) for g in bans]
        rest = "，".join(f"第 {g} 位不能全同号" for g in groups) or "可同号"
        return f"〔{' / '.join(labels)}，{rest}〕"
    return " 或 ".join(branch(*b) for b in word) or "恒不可"


def revisit(say=print):
    old = fit(Inquiry(3), tickets)
    first, = focused(old, reverse=False)
    s = Study(3, old.log)
    say(f"原来 {len(s.log)} 答", describe(s.guess()))
    s.hear(first.query, tickets(first.query))
    guess = s.guess()
    say(f"再问 {display(first.query)}，答不可。一种读法是", describe(guess))
    seed = first.observed
    rivals, questions = guard_questions(s, seed)
    say(f"只改这三个位置的合用限制，有 {len(rivals)} 种不同读法。")
    for m in questions:
        answer = tickets(m)
        s.hear(m, answer)
        say(display(m), "可" if answer else "不可")
    say("现在剩下", describe(s.guess()))
    while (m := loosen(s)) is not None:
        answer = tickets(m)
        s.hear(m, answer)
        say(f"删一项资格再问 {display(m)}", "原猜测错拒" if answer else "仍不可")
    say(f"第 {len(s.log)} 答后的猜测", describe(s.guess()))
    final = confirm(s, tickets)
    say(f"累计 {len(final.log)} 答后，这一类字在小表上已无分歧。", describe(final.word()))
    for need, _ in final.word():
        for group, proof in explain(need, final.log).items():
            say("禁同号", tuple(i+1 for i in group), f"据第 {proof.step} 答拒绝",
                display(proof.refused), "原可代入", tuple(i+1 for i in proof.route))
    teach = lesson(final.n, final.word())
    recipient = Study(final.n, teach)
    if recipient.ask() is not None or recipient.yes != final.yes:
        raise RuntimeError("交出的例子未能重建原判断。")
    say("接手者只收下列问答，便能重新确定所有小表。")
    for m, answer in teach:
        say(display(m), "可" if answer else "不可")
    say("若接手者事先知道甲乙丙可任意换名，可以只交下列问答。")
    for m, answer in compact(3, final.word(), permutations((1, 2, 4))):
        say(display(m), "可" if answer else "不可")
    return final


def repeated():
    old = fit(Inquiry(2), has_a)
    reply = a_or_bs(2)
    revised = Study(2, old.log)
    for p in focused(old, reverse=True):
        answer = reply(p.query)
        revised.hear(p.query, answer)
        if answer != p.expected:
            break
    return learn(2, reply, revised.log)


def actions(steps, menus):
    """Ask the original take.wenz. Emit no outcomes or constraints on witnesses."""
    if len(steps) not in (3, 4) or set(steps) - set("取借"):
        raise ValueError("请给出三次取借，或再接一次丙的请求。")
    lines, names = ["(子 ACTION-ANSWERS"], []
    for i, m in enumerate(menus):
        if not m or any(type(c) is not int or not 0 <= c < 8 for c in m):
            raise ValueError("请给出有三行资格的非空表。")
        pred = [predicate(j for j, mask in enumerate(m) if mask & bit) for bit in (1, 2, 4)]
        route = path([f"(数{step} {num(len(m))} {pred[k]})"
                      for step, k in zip(steps, (0, 1, 2, 2))])
        name = f"办{i}"
        names.append(name)
        lines.append(f"(出 用 透 {name} (理) () : 然否 := (数可 {route} 数全堆))")
    return "\n".join([*lines, ")", ""]), names


def answers(source, names):
    result = native(source, names)["values"]
    return tuple(result[k] for k in names)


# These four-column probes never enter Study.
LARGER = ((0, 1, 6, 0), (5, 0, 2, 0), (0, 4, 0, 3), (7, 0, 0, 0),
          (1, 2, 4, 7), (0, 0, 0, 0), (5, 5, 0, 2))


def from_actions(steps):
    # Batch the environment for efficiency. The learner sees a single reply
    # to its chosen question. Only after deciding the word do we ask wider ones.
    small = language(3).tables
    bank = dict(zip(small, answers(*actions(steps, small))))
    study = learn(3, bank.__getitem__)
    word = study.word()
    if any(holds(word, m) != y for m, y in bank.items()):
        raise RuntimeError("学得的读法与原生答复有分歧。")
    actual = answers(*actions(steps, LARGER))
    predicted = answers(*emit(3, word, LARGER))
    if actual != predicted or predicted != tuple(holds(word, m) for m in LARGER):
        raise RuntimeError("四列表上的取借、原生新字或解释器不同答。")
    return study, bank, actual


def next_request(steps):
    return answers(*actions(steps + "取", ((1, 2, 4),)))[0]


def main():
    parser = argparse.ArgumentParser(description="从失败的代入查哪些位置不能同时合用。")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--take", choices=["".join(t) for t in product("取借", repeat=3)],
                      help="让原生取借步骤回答甲乙丙的整串成否")
    mode.add_argument("--ask", type=int, choices=range(1, 4), help="逐题亲自作答，给出资格数")
    mode.add_argument("--second", action="store_true", help="改问有甲或至少两张乙")
    parser.add_argument("--native", action="store_true", help="标准输出只交新字和试题")
    parser.add_argument("--audit", action="store_true", help="亲自作答后，继续查未直接问过的小表")
    args = parser.parse_args()
    if args.audit and not args.ask:
        parser.error("--audit 与 --ask 一起用。")

    def say(*parts):
        print(*parts, file=sys.stderr if args.native else sys.stdout)

    def manual(m):
        print(display(m), "可否？请输入 1 或 0", file=sys.stderr)
        answer = input().strip()
        if answer not in ("0", "1"):
            raise ValueError("未收到完整答复。")
        return answer == "1"

    try:
        if args.take:
            study, _, actual = from_actions(args.take)
            say(args.take, f"学习时问 {len(study.log)} 张表，另核对全部小表。",
                describe(study.word()))
            say("四列新题", "".join(str(int(x)) for x in actual),
                "给甲 / 乙 / 丙三张专票，再接丙", "可" if next_request(args.take) else "不可")
        elif args.ask:
            study = learn(args.ask, manual)
            say("这是在给定表达范围内的推断。只问未定题，查不出是否越界。")
            say(describe(study.word()))
            if args.audit:
                audit(study, manual)
                say("逐表同答。换列同答与三列以外的范围还要另看。")
        elif args.second:
            study = repeated()
            say(describe(study.word()))
        else:
            study = revisit(say)
    except Outside as error:
        parser.error(f"超出这种表达范围。{display(error.need)} 可，"
                     f"{display(error.witness.refused)} 不可，仍能分别代到"
                     f"{tuple(i+1 for i in error.witness.route)}。")
    except (ValueError, EOFError) as error:
        parser.error(str(error))
    if args.native:
        demos = LARGER if args.take else tuple(m for m, _ in study.log)
        print(emit(study.n, study.word(), demos)[0], end="")


if __name__ == "__main__":
    main()
