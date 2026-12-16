"""Read the actual tables as a recipient would. Audit named claims against receipts.

The auditor gets the original ledgers. The rule chooser gets only the printed
figures. Losing the supporting record blocks attribution even if the arithmetic
still works and an executable rule can be guessed from the table.
"""

import argparse
from collections import Counter
import json
from pathlib import Path

from evidence import checked
from paid import HERE, require
from reader import propose

LOW = "低于 320 的净判对"
HIGH = "其余窗口"
TOTAL = "全部窗口"
HEADER = "只看这六个起点 | 逐批 B | 留一次 L | L 减 B"


def table(text, header):
    lines = text.splitlines()
    mark = "| " + header + " |"
    require(lines.count(mark) == 1, "missing or repeated table", header)
    body = []
    for line in lines[lines.index(mark) + 2 :]:
        if not line.startswith("|"):
            break
        cells = [x.strip().strip("*") for x in line.strip("|").split("|")]
        require(len(cells) == len(header.split("|")), "wrong width", cells)
        body.append(cells)
    require(body, "empty table")
    return body


def numerals(values):
    return [f"{v:,}".replace("-", "−") if type(v) is int else v for v in values]


def rows_match(text, header, expected):
    seen = table(text, header)
    for left, right in zip(seen, expected, strict=True):
        require(left == numerals(right), "reported row differs", header, left, right)
    return len(seen)


def records(source):
    return json.loads(checked(source))


def read_print(text):
    # Blanking the source labels or moving whole rows cannot silently change roles.
    rows = table(text, HEADER)
    require(len(rows) == 3 and {r[0] for r in rows} == {LOW, HIGH, TOTAL}, "missing stratum")
    note = {}
    for label, batch, leave, delta in rows:
        scores = [int(v.replace(",", "").replace("−", "-")) for v in (batch, leave, delta)]
        x, y, d = scores
        require(y - x == d, "bad difference", label)
        require(
            [batch, leave, delta] == [*numerals([x, y]), ("+" if d > 0 else "") + numerals([d])[0]],
            "ambiguous numerals",
            label,
        )
        note[label] = dict(B=x, L=y)
    require(all(note[LOW][m] + note[HIGH][m] == note[TOTAL][m] for m in "BL"), "bad total")
    return dict(low=note[LOW], high=note[HIGH])


def recover_challenge(data):
    net = {label: dict(B=0, L=0) for label in ("low", "high")}
    cohort = [t for t in data["trials"] if t["balance"] == 352]
    require(len(cohort) == 6 and data["arms"] == ["full", "batch", "leave"], "different group")
    for t in cohort:
        for _, batch, leave in t["histories"]:
            for method, path in [("B", batch), ("L", leave)]:
                for i in path:
                    row = t["records"][i]
                    label = "low" if row["start"] < 320 else "high"
                    net[label][method] += row.get("assessment", {}).get("judgment", 0)
    return net


def handover(text, read=records):
    """The issuer can withdraw evidence. Do not fish the same figures from a later copy."""
    note = read_print(text)
    rule = propose(note)["rule"]
    old = read("challenge")
    reply = dict(asPrinted=rule, supported=None, linked=None)
    if old is None:
        return reply
    if note != recover_challenge(old):
        return dict(reply, supported=False)
    new = read("readback")
    if new is None:
        return dict(reply, supported=True)
    return dict(
        reply,
        supported=True,
        linked=note == new["issued"]["both"] and rule == new["proposals"]["both"]["rule"],
    )


def exchange(text):
    """Swap the two strata's numeric contents, preserving both totals and all differences."""
    lines = text.splitlines()
    lo, hi = [
        [i for i, r in enumerate(lines) if r.startswith("| " + key + " |")][0]
        for key in (LOW, HIGH)
    ]
    lines[lo], lines[hi] = lines[hi].replace(HIGH, LOW, 1), lines[lo].replace(LOW, HIGH, 1)
    return "\n".join(lines)


def price_rows():
    totals = {}
    for t in records("price")["trials"]:
        for row in t["rows"]:
            for kind, policies in row["runs"].items():
                for rule, path in policies.items():
                    ledger = totals.setdefault((kind, rule), [0] * 6)
                    trace = [t["records"][i] for i in path]
                    good = [
                        r["action"] in ("keep", "flip")
                        and r["assessment"]["quality"][r["action"]] > 0.2025
                        for r in trace
                    ]
                    delta = [
                        *good,
                        all(good),
                        sum(r.get("paid", 0) for r in trace),
                        sum(len(r.get("receipt", [])) for r in trace),
                    ]
                    for i, v in enumerate(delta):
                        ledger[i] += v
    for plan, title in [("ring", "固定环"), ("local", "当地")]:
        for k, name in zip(
            ("full", "batch", "leave", "one"), ("整笔", "逐批", "留一次", "一批"), strict=True
        ):
            yield [title + "，" + name, *totals[plan, k]]


def score_rows(trials):
    net = Counter()
    for t in trials:
        for rule, paths in t["paths"].items():
            net[rule] += sum(
                t["records"][i].get("assessment", {}).get("judgment", 0)
                for path in paths
                for i in path
            )
    for end in ("BB", "BL", "LB", "LL"):
        yield ["B" + end, net["B" + end], "L" + end, net["L" + end]]
    yield ["实时 BL", net["BL"], "反向 LB", net["LB"]]


def comparison_rows():
    data = records("appeal")
    for method, name in [
        ("BL", "实时 BL"),
        ("BBB", "在位 BBB"),
        ("BLL", "固定 BLL"),
        ("opening", "按初款一次选定"),
    ]:
        net = errors = retired = fee = 0
        margins = []
        for t in data["trials"]:
            rule = (
                data["train"].get(str(t["balance"]), data["default"])
                if method == "opening"
                else method
            )
            paths = t["paths"][rule]
            frequency = Counter(i for path in paths for i in path)
            total = 0
            for i, count in frequency.items():
                r = t["records"][i]
                score = r.get("assessment", {}).get("judgment", 0)
                total += count * score
                errors += count * (score == -1)
                retired += count * (r["action"] == "retire")
                fee += count * r["paid"]
            require(total == t["net"][rule], "aggregate")
            net += total
            margins.append(t["net"]["BL"] - total)
        wins = "、".join(
            map(str, [sum(d > 0 for d in margins), margins.count(0), sum(d < 0 for d in margins)])
        )
        yield [
            name,
            net,
            errors,
            retired,
            fee,
            *(["—", "—"] if method == "BL" else [wins, min(margins)]),
        ]


def pursuit_rows():
    paths = records("pursuit")["paths"]
    for method, label in [
        ("learned", "依旧材料辨认，前后同换"),
        ("named", "知道环境名字，直接选消失"),
        ("first", "没有旧材料，恒取首入口"),
        ("cycle", "四处轮流"),
        ("highest", "保留读法但从最高初款查起"),
        ("changed", "名字只在新处改换"),
    ]:
        first = [
            next((j for j, step in enumerate(p["steps"], 1) if step[4] == "counterexample"), None)
            for p in paths[method]
        ]
        hit = sum(v is not None for v in first)
        if method == "cycle":
            require(max(first) == 4, "late cycle")
            hit = f"{hit}，最迟第四次"
        yield [label, first.count(1), hit]


def outcome_rows():
    initial = [r for t in records("extension")["trials"] for r in t["records"]]
    later = records("after")["trials"]
    for r, t in zip(initial, later, strict=True):
        require(
            r["end"] == t["start"]
            and r["outgoing"] == t["inherited"]
            and r["world"] == t["source"]
            and r["action"] == t["previous"],
            "inconsistent continuation",
        )
    for rule, label in [
        ("direct", "收到非空就用，够路费即可"),
        ("confirmed", "之前明确保留或翻转才用"),
        ("review", "重新付费，取得明确的非空决定才用"),
        ("hold", "暂停使用"),
    ]:
        acts = [f["uses"][rule] for t in later for f in t["children"]]
        yield [
            label,
            sum(a["used"] for a in acts),
            sum(a["quality"] > 0 for a in acts),
            sum(a["quality"] < 0 for a in acts),
            sum(a["cost"] for a in acts),
        ]


def arrival_rows():
    signals = [
        (s["role"], z)
        for t in records("arrival")["trials"]
        for s in t["scenes"]
        for z in s["signals"]
    ]
    for method, label in [
        ("stay", "只按自己原分，不改"),
        ("always", "一有沉默就改"),
        ("invite", "只问意向"),
        ("cause", "先辨原因，能直接推断时免查"),
        ("joint", "先问意向，再辨剩余原因"),
        ("forgot", "撤去旧凭据"),
        ("denied", "撤去改路权"),
        ("reversed", "约定暗改，仍沿用旧读法"),
    ]:
        values = Counter()
        for role, z in signals:
            want = z["intent"] == "invite"
            go = z["actions"][method]["move"]
            judged = z["actions"][method]["cause"]
            values.update(
                move=go,
                served=go and role and want,
                missed=not go and role and want,
                violation=go and not want,
                right=judged == role,
                wrong=judged is not None and judged != role,
            )
        shown = (
            [values["right"], values["wrong"]]
            if values["right"] + values["wrong"]
            else ["未作答", "未作答"]
        )
        yield [
            label,
            values["move"],
            values["served"],
            values["missed"],
            values["violation"],
            *shown,
        ]


SCORE_HEADER = "策略 | 实际合计 | 策略 | 实际合计"


def example_rows(trials):
    t = next(x for x in trials if x["seed"] == 120)
    moves = {
        "flip": "翻转",
        "empty": "无信",
        "retire": "停用",
        "wait": "等待",
        "unresolved": "未定",
    }

    def show(method):
        events = [t["records"][i] for i in t["paths"][method][1280]]
        require(
            [r["world"] for r in events] == ["mixflip", "erase", "mix", "mix"]
            and not any(r["price"] for r in events),
            "different history",
        )
        return [
            moves[r["action"]] + ("" if r["action"] == "empty" else f"余 {r['end']}")
            for r in events
        ]

    require(show("BL") == show("BBB"), "counterexample split")
    return [["BBB 与实时 BL", *show("BL")], ["LLL", *show("LLL")]]


def transfer_rows(trials):
    from heir import catalogue, provision, full_receipts, pass_on

    boxes = catalogue(trials), provision(trials), full_receipts(trials)
    for mode, label in [
        ("receipts", "交结论和已购收据"),
        ("conclusion", "只交结论，要求独立复核"),
        ("naive", "先按顺序全查首窗"),
        ("reserve", "留四次给新问题"),
        ("noAuthority", "交证据，撤去改判权"),
        ("sealed", "不许查档"),
        ("hold", "维持原判，不重查"),
    ]:
        t = pass_on(*boxes, 32, mode)
        result = (
            "能"
            if t["decision"] == "reopen comparison"
            else ("还不能" if mode == "naive" else "不能")
        )
        yield [
            label,
            t["firstPaid"],
            t["recheck"],
            len(t["trial"]["findings"]),
            t["balance"],
            result,
        ]


def old_rows():
    from retrospect import forty_eight

    old = forty_eight()
    for key, label in [
        ("forward.0", "先维持后反转，传话免费"),
        ("forward.1", "原序，传一段收 1"),
        ("reverse.0", "先反转后恢复，传话免费"),
        ("reverse.1", "逆序，传一段收 1"),
    ]:

        def show(second):
            if second["action"] == "wait":
                return "等待"
            require(second["action"] == "flip", "wrong turn")
            return ("再" if key.startswith("reverse") else "") + f"翻转，余 {second['end']}"

        first, two = old["full." + key]
        other, three = old["batch." + key]
        require(first == other, "different first payment")
        yield [label, first["end"], show(two), show(three)]


def route_rows():
    t = next(t for t in records("arrival")["trials"] if t["seed"] == 282)
    c = next(s["continued"] for s in t["scenes"] if s["roles"] == [0, 3, 1, 2] and s["loss"] == 3)
    f = c["founding"]
    d, e, extra = f["D"], f["E"], f["extra"]
    require(c["extended"] and c["both"] and {"new", "old"} <= set(extra), "not established")
    yield ["经 3 传两段", len(c["route"]), d["start"], "两人约成"]
    yield [
        "D，先查再拟合和选择",
        d["start"] - d["end"],
        d["end"],
        f"增添一项，外部质量约 {d['Q']:.3f}",
    ]
    yield ["E，凭另买的读数复核", e["start"] - e["end"], e["end"], "保留"]
    yield ["另取一批验证", extra["paid"], extra["end"], "新旧程序在这一批的证据都留档"]
    for world, relation, action in [("mix", "维持", "保留"), ("mixflip", "反转", "翻转")]:
        r = c["renewed"][world]
        yield ["若双方另约且关系" + relation, r["paid"], r["end"], "直接传一段后" + action]


def proof_rows():
    import frontier

    data = frontier.run()["score"]
    a, b = (data[name] for name in ("adaptive", "fixed"))
    require(a["harm"] == a["flip"], "unequal tasks")
    for n in range(5):
        yield [n] + [
            x[k][n] or "无解"
            for x, k in [(a, "harm"), (a, "either"), (a, "joint"), (b, "either"), (b, "joint")]
        ]


def split_rows():
    from crossing import receipt

    for tag, row in zip(("甲，关系反转", "乙，关系消失"), receipt(), strict=True):
        half = row["half"]
        yield [
            tag,
            *(f"{value:.3f}" for value in [*half["halves"], half["whole"]]),
            {"keep": "保留", "unresolved": "未定"}[row["reply"]],
            f"{row['quality']:+.3f}".replace("-", "−"),
        ]


def commitment_rows(data):
    for method, name in [
        ("avoid", "只求不交付负分预测"),
        ("tell", "说准直接沿用是否得负分"),
        ("deliver", "两种未来都实际交付过线的程序"),
        ("together", "对三题保留任选一题的能力"),
        ("without", "撤去复核权后仍能保证交付过线"),
    ]:
        yield [name, sum(t["answers"][method] for t in data)]


def response_rows(data):
    for msg, span in [("原两种", range(2)), ("新两种", range(2, 4))]:
        for key, rule in [
            ("cautious", "保守"),
            ("majority", "多数"),
            ("constant", "恒答不会差"),
            ("exchanged", "调换两列"),
        ]:
            right = wrong = missing = paid = 0
            for t in data:
                for i in span:
                    step = t["children"][i]
                    paid += step["attempt"]["paid"] if key != "constant" else 0
                    a = t["reader"]["proposed"][i][key]
                    if a is None:
                        missing += 1
                    elif a == (step["uses"]["direct"]["quality"] < 0):
                        right += 1
                    else:
                        wrong += 1
            yield [msg + "，" + rule, right, wrong, missing, paid]


def defense_rows(source, methods):
    events = [e for t in records(source)["trials"] for e in t["children"]]
    require(len(events) == 1536, "wrong number of positions")
    for key, name in methods:
        good = bad = paid = lost = 0
        for e in events:
            revision = e["revision"]
            if source == "second":
                use, fee = revision["issued"][key], revision["fees"][key]
            else:
                pi = e["test"]["policies"][key]
                use, fee = pi["use"], pi["fee"]
                if fee:
                    original, reduced = [
                        all(
                            r["action"] in ("keep", "flip")
                            and r["assessment"]["quality"][r["action"]] > 0.2025
                            for r in revision["next"][stage]
                        )
                        for stage in ("original", "reduced")
                    ]
                    lost += original and not reduced
            paid += e["attempt"]["paid"] + fee
            value = e["uses"]["review"]["quality"] if use else 0
            good += value > 0
            bad += value < 0
        yield [name, good, bad, paid] + ([lost] if source == "halves" else [])


def corrections(text):
    turn = records("turn")["trials"]
    require(len(turn) == 128, "wrong sample")
    return {
        "356": rows_match(
            text,
            "第二轮可能 | 前半批 | 后半批 | 整批 | 追加一批的答复 | 本次使用相对停用",
            split_rows(),
        ),
        "turn": rows_match(text, "对同一份交接提出的要求 | 128 份中办得到", commitment_rows(turn)),
        "carry": rows_match(text, "变化与读法 | 答对 | 答错 | 未定 | 支出", response_rows(turn)),
        "second": rows_match(
            text,
            "如何接过三行表 | 正分 | 负分 | 支出",
            defense_rows(
                "second",
                [
                    ("old", "维持旧规"),
                    ("halt", "暂停所有交付"),
                    ("pause", "标中就暂停"),
                    ("word", "只在原表错答的类加查"),
                    ("again", "在交付曾得负分的类加查"),
                    ("ignore", "同价买完仍照旧"),
                ],
            ),
        ),
        "halves": rows_match(
            text,
            "在新起点怎样查 | 正分 | 负分 | 支出 | 失去后续",
            defense_rows(
                "halves",
                [
                    ("old", "旧规"),
                    ("pause", "标中就暂停"),
                    ("first", "只看前半"),
                    ("last", "只看后半"),
                    ("both", "两半都支持才用"),
                    ("again", "能付就加查"),
                    ("reserve", "留 97 再加查"),
                    ("disagree", "分歧再查"),
                ],
            ),
        ),
    }


def audit_tables(payment):
    require(handover(payment)["linked"] is True, "no verified link from report to trial")
    review = (HERE / "REVIEW.zh.md").read_text()
    field = (HERE / "FIELD.zh.md").read_text()
    trials = records("readback")["trials"]
    review_counts = {
        "readback": rows_match(review, SCORE_HEADER, score_rows(trials)),
        "example": rows_match(
            review, "真实执行 | 第一窗 | 第二窗 | 第三窗 | 第四窗", example_rows(trials)
        ),
        "transfer": rows_match(
            review, "交接条款 | 首查 | 复查新支出 | 后问 | 余 | 能否重开", transfer_rows(trials)
        ),
    }
    del trials
    return {
        **review_counts,
        **corrections((HERE / "CORRECTION.zh.md").read_text()),
        "route": rows_match(field, "同一份新关系上的事件 | 支出 | 余款 | 实际结果", route_rows()),
        "old": rows_match(
            payment, "从同一本账走两窗 | 第一次以后 | 整笔第二次 | 逐批第二次", old_rows()
        ),
        "prices": rows_match(
            (HERE / "PROOFS.zh.md").read_text(),
            "后人能开几处 | 事先指定 A 或 B 其中一题 | 收信后任选一题 | 两题同办 | 预排地点再任选一题 | 预排地点且两题同办",
            proof_rows(),
        ),
        "challenge": 3,
        "price": rows_match(
            payment,
            "安排与开工规则 | 第一窗 | 第二窗 | 第三窗 | 三次都成 | 总支出 | 共买几批",
            price_rows(),
        ),
        "appeal": rows_match(
            review,
            "谁在行动 | 净判对 | 真错 | 停用 | 总支出 | BL 相对它胜、平、负 | BL 最差起点分差",
            comparison_rows(),
        ),
        "pursuit": rows_match(
            review, "入口换名的办法 | 24 种中首查就找到的种数 | 12 次内找到的种数", pursuit_rows()
        ),
        "after": rows_match(
            review, "给后来者的规则 | 实际投入使用 | 好于停用 | 差于停用 | 总支出", outcome_rows()
        ),
        "arrival": rows_match(
            field,
            "沉默时采用的办法 | 改路 | 履行邀请 | 漏掉邀请 | 无邀请却改 | 原因答对 | 原因答错",
            arrival_rows(),
        ),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--payment", type=Path, default=HERE / "PAYMENT.zh.md")
    parser.add_argument("--exercise", choices=["swap", "no-receipts", "no-trial", "original"])
    args = parser.parse_args()
    text = args.payment.read_text()
    if args.exercise:
        missing = {"no-receipts": "challenge", "no-trial": "readback"}.get(args.exercise)
        print(
            json.dumps(
                handover(
                    exchange(text) if args.exercise == "swap" else text,
                    lambda k: None if k == missing else records(k),
                )
            )
        )
    else:
        print("Report rows", audit_tables(text))
