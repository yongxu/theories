"""Which ticket numbers can a receiver commit to before learning the hidden row?"""
import argparse
from itertools import combinations, permutations
import json
import subprocess

if __package__:
    from .handoff_native import label, lean_diagnoses, native, policy_source, questions, require, routes
else:
    from handoff_native import label, lean_diagnoses, native, policy_source, questions, require, routes

X = ("AB", "AC", "BC")
BOARDS = {"X": X, "Y": (X[2], X[0], X[1]), "Z": (X[1], X[2], X[0])}
BOARDS.update(zip("UVW", sorted(set(permutations(X)) - set(BOARDS.values())), strict=True))
EVENTS = tuple(p + str(i) for p in "ABC" for i in range(1, 4))


def boards(names, revoke=None):
    """A public cancellation can only remove a permission that existed."""
    require(revoke is None or revoke in EVENTS, "请给出要撤销的资格，例如 A2。")
    require(names and len(set(names)) == len(names) and set(names) <= BOARDS.keys(), "请核对处境名。")
    rows = []
    for key in names:
        pile = list(BOARDS[key])
        if revoke:
            person, idx = revoke[0], int(revoke[1]) - 1
            if person not in pile[idx]:
                continue
            pile[idx] = pile[idx].replace(person, "")
        rows.append((key, tuple(pile), "ABC"))
    require(rows, "这些处境都没有这项资格，公告不可能发生。")
    return tuple(rows)


def first(pile):
    """The second request becomes known after A takes a ticket."""
    valid = all(t and set(t) <= set("ABC") and len(set(t)) == len(t) for t in pile)
    require(1 <= len(pile) <= 3 and valid, "请给出一至三张票，票面只列 A、B、C，每人至多一次。")
    return tuple((p, tuple(pile), "A" + p) for p in "BC")


def before_notice(board):
    """The entire initial board is known. Only B or C can lose a permission."""
    pile = BOARDS[board]
    return tuple((event, boards([board], event)[0][1], "ABC") for event in EVENTS
                 if event[0] != "A" and event[0] in pile[int(event[1])-1])


def subsets(items):
    items = tuple(items)
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def shared(options, keys):
    return set.intersection(*(options[k] for k in keys))


def diagnose(options):
    # One impossible row overrides a signal conflict elsewhere. Afterwards
    # enumerate *all* inclusion-minimal failures, including non-pairwise ones.
    empty = [key for key, acts in options.items() if not acts]
    if empty:
        return {"kind": "noAction", "rows": empty}
    common = shared(options, options)
    if common:
        return {"kind": "rule", "choices": sorted(common)}
    minimal = []
    for group in subsets(options):
        if group and not any(set(g) <= set(group) for g in minimal) and not shared(options, group):
            minimal.append(group)
    return {"kind": "needsSignal", "conflicts": minimal}


def supplement(rows, options):
    """Smallest fixed set of yes/no facts from the stated menu. No adaptive queries."""
    if len(rows[0][2]) == 2:
        candidates = {"下一位是乙": {key for key, _, word in rows if word[1] == "B"}}
    else:
        candidates = {q: {key for key, pile, _ in rows if q[0] in pile[int(q[1])-1]} for q in EVENTS}
    for qs in subsets(candidates):
        groups = {}
        for key in options:
            code = "".join("是" if key in candidates[q] else "否" for q in qs)
            groups.setdefault(code, []).append(key)
        if all(shared(options, group) for group in groups.values()):
            return {"ask": qs, "reply": {code: min(shared(options, group)) for code, group in groups.items()}}
    return None


def check_lean(options, menu, response):
    keys = tuple(options)

    def at(items, i):
        require(type(i) is int and 0 <= i < len(items), "Lean 答复中有越界下标。")
        return items[i]

    diagnosis = diagnose(options)
    kind = diagnosis["kind"]
    require(response["kind"] == kind, "Lean 与按路径所得诊断不同。")
    if kind == "rule":
        require(at(menu, response["action"]) in diagnosis["choices"], "Lean 建议的行动未必通用。")
    elif kind == "noAction":
        require(at(keys, response["row"]) in diagnosis["rows"], "Lean 指出的处境仍有分法。")
    else:
        conflict = tuple(sorted(at(keys, i) for i in response["rows"]))
        require(any(conflict == tuple(sorted(g)) for g in diagnosis["conflicts"]),
                "Lean 所报冲突不成立或仍能缩小。")


def solve(groups, lean=False, first_only=False):
    reports, jobs, checks = {}, [], []
    for name, rows in groups.items():
        source, items = questions(rows, first_only)
        first_move = first_only or len(rows[0][2]) == 2
        receipt = native(source, items)
        plans, options = routes(rows, receipt.pop("values"), first_only)
        decision = diagnose(options)
        if decision["kind"] == "needsSignal":
            decision["supplement"] = supplement(rows, options)
        records = [{"id": key, "pile": pile, "word": word, "paths": plans[key],
                    "choices": sorted(options[key])} for key, pile, word in rows]
        reports[name] = {"rows": records, "decision": decision, "native": receipt}
        if first_move:
            reports[name]["commitment"] = "first"
            reports[name]["laterKnown"] = ("原表与三人请求已知，首票交出后才得知撤销哪项资格"
                                            if first_only else "票面已知，首票交出后才得知下一人是谁")
            if decision.get("supplement"):
                decision["supplement"]["timing"] = "此选法要求把未来消息提前到决定前"
                decision["advanceCode"] = codebook({"提前得知": options})
        if decision["kind"] == "rule" or decision.get("supplement"):
            policy = policy_source(rows, decision, first_only)
            proof = native(policy, ["交后可行"])
            require(proof.pop("values")["交后可行"], "建议的交法未通过原生复核。")
            reports[name]["policy"] = proof
        if lean:
            n = len(rows[0][1])
            menu = ([str(i+1) for i in range(n)] if first_move
                    else [label(plan) for plan in permutations(range(n), 3)])
            jobs.append([[act in choices for act in menu] for choices in options.values()])
            checks.append((options, menu))
    if lean:
        answers, _ = lean_diagnoses(jobs)
        for (options, menu), response, report in zip(checks, answers, reports.values(), strict=True):
            check_lean(options, menu, response)
            report["leanChecked"] = True
    return reports


def partitions(ids):
    """All partitions exactly once, by inserting the next ID into one block or a new one."""
    if not ids:
        yield ()
        return
    for blocks in partitions(ids[:-1]):
        for i in range(len(blocks)):
            yield blocks[:i] + (blocks[i] + ids[-1:],) + blocks[i+1:]
        yield blocks + (ids[-1:],)


def codebook(tables):
    """One encoder chosen before public news. A different decoder per announcement."""
    ids = tuple(dict.fromkeys(k for options in tables.values() for k in options))
    for blocks in sorted(partitions(ids), key=len):
        decoder = {}
        for event, options in tables.items():
            # An impossible combination of announcement and message needs no answer.
            targets = [tuple(k for k in group if k in options) for group in blocks]
            feasible = [shared(options, g) if g else None for g in targets]
            if any(s == set() for s in feasible):
                break
            decoder[event] = [min(s) if s else None for s in feasible]
        else:
            return {"size": len(blocks), "encode": blocks, "decode": decoder}
    raise ValueError("至少有一个处境本身无可行分法，任何消息都不够。")


def atlas(lean=False):
    # Holding the physical state stable, vary only the timing of the message.
    reports = solve({q or "原": boards(BOARDS, q) for q in (None, *EVENTS)}, lean)
    tables = {q: {r["id"]: set(r["choices"]) for r in rep["rows"]} for q, rep in reports.items()}
    after = {q: codebook({q: t}) for q, t in tables.items()}
    return {"groups": reports, "fixed": after["原"], "before": codebook(tables),
            "after": {"size": max(book["size"] for book in after.values()), "byEvent": after}}


def describe(report):
    decision = report["decision"]
    for row in report["rows"]:
        print(row["id"], "/".join(row["pile"]), row["word"], "能走", "、".join(row["paths"]) or "无")
    if decision["kind"] == "rule":
        print("可以先交", "、".join(decision["choices"]))
    elif decision["kind"] == "noAction":
        print("这些处境本来就分不出，补消息无用", "、".join(decision["rows"]))
    else:
        print("各自可行。以下每组至少要分成两类", "，".join("/".join(g) for g in decision["conflicts"]))
        fix = decision["supplement"]
        if fix:
            reply = "，".join(f"{answer}选{choice}" for answer, choice in fix["reply"].items())
            qs = [q if q == "下一位是乙" else f"{q[0]}能用{q[1]}号票" for q in fix["ask"]]
            if "timing" in fix:
                print("按原时序来不及。以下选法以消息提前为条件。")
            print("若能在决定前得知" + "、".join(qs) + "，" + reply)
            if "advanceCode" in decision and len(qs) > 1:
                book = decision["advanceCode"]
                print("若允许提前合并回答，" + "，".join(
                    "或".join(group) + "被撤时选" + action
                    for group, action in zip(book["encode"], book["decode"]["提前得知"], strict=True)))
    if report.get("leanChecked"):
        print("Lean 已从逐行可选项重查诊断。")


def main():
    p = argparse.ArgumentParser(description="票号从 1 起。A2 表示甲有资格拿第 2 张票。")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--boards", nargs="+", choices=BOARDS, help="只知道可能是哪几张表，须同时报出三个票号")
    mode.add_argument("--first", nargs="+", metavar="票面", help="先分给甲，后来者可能为乙或丙")
    mode.add_argument("--commit", choices=BOARDS, help="原表全知，先给甲一张，再公开撤销乙或丙的一项资格")
    mode.add_argument("--atlas", action="store_true", help="按公告时机穷举消息分组")
    p.add_argument("--revoke", choices=EVENTS, help="公开撤销原有的一项资格")
    p.add_argument("--lean", action="store_true", help="再用 Dao 诊断可选项")
    out = p.add_mutually_exclusive_group()
    out.add_argument("--json", action="store_true")
    out.add_argument("--native", action="store_true", help="只展开待核验的原生问题")
    out.add_argument("--policy", action="store_true", help="输出已核验的原生选法及接手律")
    args = p.parse_args()
    if args.revoke and (args.first or args.atlas or args.commit):
        p.error("撤销只适用于报三张票号。")
    if args.native and (args.atlas or args.lean):
        p.error("--native 只打印一组输入，不执行诊断。")
    if args.policy and args.atlas:
        p.error("--policy 每次只接一组输入。")
    try:
        if args.atlas:
            data = atlas(args.lean)
            if not args.json:
                for key, name in [("fixed", "无撤销"), ("before", "先发消息"), ("after", "先听公告")]:
                    print(name, "最少消息种数", data[key]["size"])
                print("用 --json 查每种消息的分组和按公告选用的分法。")
                return
        else:
            early = bool(args.commit)
            if early:
                rows = before_notice(args.commit)
            else:
                rows = first(args.first) if args.first else boards(args.boards or "XYZ", args.revoke)
            if args.native:
                print(questions(rows, early)[0], end="")
                return
            data = solve({"query": rows}, args.lean, early)["query"]
            if args.policy:
                print(policy_source(rows, data["decision"], early), end="")
                return
            if not args.json:
                if early:
                    print("甲选票时已知原表", "/".join(BOARDS[args.commit]), "。乙丙的撤销公告在选择之后才到。")
                describe(data)
                return
        print(json.dumps(data, ensure_ascii=False, indent=2))
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.TimeoutExpired) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
