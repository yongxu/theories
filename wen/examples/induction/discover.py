"""Ask a person or replay an existing response policy, then write a native word."""
from __future__ import annotations

import argparse
import sys
from pathlib import Path

if __package__:
    from .learn import Conflict, Inquiry, Menu, Word, applies, bits, orient
    from .native import emit_choices
else:
    from learn import Conflict, Inquiry, Menu, Word, applies, bits, orient
    from native import emit_choices

ROOT = Path(__file__).resolve().parents[3]


def fit(inquiry, reply, width=None, *, fixed=False):
    while (menu := inquiry.ask(width, fixed=fixed)) is not None:
        inquiry.hear(menu, reply(menu))
    return inquiry


def columns(snapshot) -> Menu:
    rows = snapshot["rows"]
    if any(value is None for row in rows for value in row["ok"].values()):
        raise ValueError("cannot treat incomplete entries as refusals")
    return tuple(sum(1 << i for i, row in enumerate(rows) if row["ok"][a["id"]])
                 for a in snapshot["actions"])


def offer(snapshot, menu: Menu):
    """Change only the list of alternatives and their incidence with the rows."""
    actions = [{"id": f"m{j}", "label": str(j)} for j in range(len(menu))]
    rows = [dict(row, ok={a["id"]: bool(col & (1 << i))
                          for a, col in zip(actions, menu)})
            for i, row in enumerate(snapshot["rows"])]
    return dict(snapshot, actions=actions, rows=rows)


def mirror_reply(snapshot):
    # The evaluator is outside the learner. Only one Boolean escapes per call.
    sys.path.insert(0, str(ROOT))
    try:
        from mirror.response import evaluate
    finally:
        sys.path.pop(0)

    def answer(menu):
        table = offer(snapshot, menu)
        result = evaluate({"schema": "dao-response-v1", "before": table, "current": table})
        kind = result["before"]["kind"]
        if kind not in ("rule", "blocked"):
            raise ValueError("undecided response policy")
        return kind == "rule"

    return answer


def tickets(menu: Menu) -> bool:
    """Independent responder. Each of three people needs their own ticket."""
    served = {0}
    for col in menu:
        served |= {used | (1 << row) for used in served for row in bits(col)}
    return 7 in served


def group(mask):
    return "".join("甲乙丙丁"[i] for i in bits(mask)) or "无"


def describe(word: Word):
    return " 或 ".join(" 且 ".join(f"同({group(b)})" for b in branch) or "恒可"
                       for branch in word) or "恒不可"


def display(menu):
    return " / ".join(group(c) for c in menu)


def main():
    parser = argparse.ArgumentParser(description="只凭匿名选项的整题答复，反推哪些位置要共用见证。")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--tickets", action="store_true", help="复现分票失败，重用原答复再推导")
    mode.add_argument("--ask", type=int, choices=range(1, 5), help="自己答题，给出位置数")
    mode.add_argument("--source", type=Path, default=ROOT / "wen/web/response-rehearsal.json",
                      help="已有的 dao-response-v1 完整表。使用其读数设置进行假设改表")
    parser.add_argument("--snapshot", choices=("before", "current"), default="current")
    parser.add_argument("--width", type=int, help="每问最多给几项选择")
    parser.add_argument("--reuse", type=Path, help="从另一份表的 before 学一个旧字并尝试复用")
    parser.add_argument("--audit", action="store_true", help="一至三处，复核不同选项能否合用的假设")
    parser.add_argument("--axes", action="store_true", help="另查交换匿名方阵两轴后能否分辨，仅三处")
    parser.add_argument("--native", action="store_true", help="将唯一结果的原生《文》写到标准输出")
    args = parser.parse_args()

    def say(*text):
        print(*text, file=sys.stderr if args.native else sys.stdout)

    if args.reuse and (args.tickets or args.ask):
        parser.error("--reuse 只与自动读表一起用。")
    if args.tickets:
        if args.width is not None or args.axes:
            parser.error("--tickets 使用一到三列的完整问题。")
        n, reply = 3, tickets
    elif args.ask:
        n = args.ask
        say("每行列出各选项能满足的位置，用 / 隔开。问整个安排能否办到。")
        say("先假设每个旧选项都能换成不差的一个时，成功不会变为失败。")
        say("这暂时容许多个旧选项换成同一个。复核时仍按自己原来的约定回答。")

        def reply(menu):
            say(display(menu), "  能办到吗？输入 1 或 0")
            while True:
                line = sys.stdin.readline()
                if not line:
                    raise SystemExit("尚未获得回答，未生成定义。")
                if line.strip() in ("0", "1"):
                    return line.strip() == "1"
                say("只接受 1 或 0。")
    else:
        sys.path.insert(0, str(ROOT))
        try:
            from mirror.response import load_bundle
        finally:
            sys.path.pop(0)
        snapshot = load_bundle(args.source)[args.snapshot]
        n = len(snapshot["rows"])
        if any(row["values"][k] is None for row in snapshot["rows"] for k in snapshot["visible"]):
            parser.error("可见读数存在未知项。")
        original = columns(snapshot)
        reply = mirror_reply(snapshot)
    if not 1 <= n <= 4 or (args.width is not None and args.width < 1):
        parser.error("支持一至四个位置，每问至少有一个选项。")

    if args.audit and (n > 3 or args.width is not None):
        parser.error("--audit 要求最多三个位置，且能给足三个选项。")
    if args.axes:
        if n != 3 or args.ask or args.width is not None:
            parser.error("--axes 只用于三个位置的完整自动试问。")
        readings, log, conflicts = orient(reply)
        say("匿名方阵另试", len(log), "问，仍可行的选项方向",
            ["行" if flip else "列" for flip in readings])
        for flip, error in conflicts:
            say("排除按" + ("行" if flip else "列") + "取选项",
                display(error.accepted), "可，但", display(error.refused), "不可")
        if False not in readings:
            raise SystemExit("表的原方向与答复不相容。")
    trial = fit(Inquiry(n), reply, args.width)
    for q, (menu, result) in enumerate(trial.log, 1):
        say(f"{q:2d}  {display(menu)}  →  {'可' if result else '不可'}")
    say("同(甲乙) 表示甲、乙至少有一个共同选择。不同组可重用同一选择。")
    more = trial.ask()
    if more:
        low, high = trial.bounds()
        say("未定。以下两种读法都符合已有的回答。")
        say("较严", describe(low))
        say("较宽", describe(high))
        say("能分开它们的一问", display(more))
        if args.native:
            raise SystemExit("未定，未生成定义。")
        return

    if args.audit or args.tickets:
        say("复核前的读法", describe(trial.word()))
        questions = trial.audit()
        say("需复核", len(questions), "个边界，遇到首次冲突即停止使用旧字。")
        for table in questions:
            result = reply(table)
            say("复核边界", display(table), "→", "可" if result else "不可")
            try:
                trial.hear(table, result)
            except Conflict as exc:
                say(f"{display(exc.accepted)} 可，但 {display(exc.refused)} 不可。原假设失效。")
                if not (args.ask or args.tickets):
                    raise SystemExit("未生成定义。") from None
                say("保留全部答复，改为不同选项必须各有一份替代。限一至三项。")
                try:
                    revised = trial.reopen()
                    fit(revised, reply)
                except Conflict as newer:
                    raise SystemExit(f"新假设仍冲突 {newer}，未生成定义。") from None
                learned = revised.word()
                say("沿用", len(trial.log), "次，追加", len(revised.log) - len(trial.log), "次。")
                say("同一方案的各组要用不同份。")
                say(" 或 ".join(" 且 ".join("一份供" + group(mask) if mask else "任一份" for mask in plan)
                               for plan in learned.choices) or "恒不可")
                if args.native:
                    print(emit_choices(n, learned), end="")
                return

    word = trial.word()
    say("在保序假设下，唯一的极小表示为", describe(word))
    if not args.ask and not args.tickets:
        prediction = applies(word, original)
        say("用回原表", display(original), "→", "可" if prediction else "不可")
        if prediction != reply(original):
            raise SystemExit("原表推翻了假设，未生成定义。")
    earlier = None
    if args.reuse:
        prior = load_bundle(args.reuse)["before"]
        m = len(prior["rows"])
        if m > 4 or any(r["values"][k] is None for r in prior["rows"] for k in prior["visible"]):
            parser.error("旧表最多四个位置，需完整的可见读数。")
        oracle = mirror_reply(prior)
        previous = fit(Inquiry(m), oracle, args.width)
        if previous.ask() is not None:
            raise SystemExit("旧表的读法未定，未生成定义。")
        original = columns(prior)
        if previous.predict(original) != oracle(original):
            raise SystemExit("旧表推翻了旧字，未生成定义。")
        earlier = m, previous.word()
        say("另从旧表学得", describe(previous.word()))
    source = emit_choices(n, word, earlier=earlier)
    if earlier:
        say("复用次数", source.count("(旧字 A "))
    if args.native:
        print(source, end="")


if __name__ == "__main__":
    main()
