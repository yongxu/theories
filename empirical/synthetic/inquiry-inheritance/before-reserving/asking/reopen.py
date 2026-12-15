"""What is the paid answer worth if it also changes what follows?"""
from collections import Counter
from fractions import Fraction
import json
import math

from continuation import (BASE, S, learn, old, choices, wire, from_row, close, inquiry,
                          end, joint, result)
from traceback_letters import prefix, older
from score import load, need, SITES, book, group


def column(z):
    return z["tails"][0] if z["tails"] else None


def alternatives(r, history, policy, groups, example):
    if "B" not in r:
        return
    p = from_row(r)
    c = wire(r, r["B"]["D"]["received"])
    try:
        for site, mode in enumerate(SITES):
            letter = policy[f"{site}/{group(r)}"]
            path = r["B"][mode][letter]
            for rule in ("review", "ignore", "copy"):
                h = end(p, c, mode, path, rule)
                if rule == "review":
                    need(h == history[mode][letter]["read"], "H baseline changed")
                tails = h["tails"]
                score = [z["use"]["quality"] for z in tails] or [0., 0.]
                groups[mode, rule].append(dict(seed=r["seed"], start=int(bool(tails)),
                    earn=dict(tails[0]["bills"])["income"] if tails else 0, end=h["end"],
                    post=int(h["receipt"] is not None), spare=int(min(h["end"]) >= 16*S),
                    normal=score[0], reversed=score[1], both=int(min(score) > .05)))
                if r["seed"] == 1276154 and mode == "split":
                    example[rule] = groups[mode, rule][-1]
    finally:
        close(p)


def compare(groups):
    out = {}
    for (mode, rule), rows in groups.items():
        base = groups[mode, "review"]
        diff = Counter()
        for a, b in zip(rows, base, strict=True):
            l, r = (x-y for x, y in zip(a["end"], b["end"], strict=True))
            need(l == r and a["seed"] == b["seed"], "unpaired funds")
            diff["same" if not l else "up" if l > 0 else "down"] += 1
            diff["change"] += l
            diff["enter" if a["start"] != b["start"] else "shared"] += l
        out[mode+"/"+rule] = dict(n=len(rows), totals={
            k: sum(row[k] for row in rows) for k in ("start", "earn", "post", "spare", "both")},
            meanQ=[math.fsum(row[k] for row in rows)/len(rows) for k in ("normal", "reversed")],
            wallets=[sum(row["end"][j] for row in rows) for j in (0, 1)], difference=diff)
    return out


def expect(cases, roots):
    """Give the two actual sites half each. Condition on all other randomness."""
    def mass(key, value, k):
        return sum((Fraction(z["weight"])*z["passes"][k] for z in cases
                    if z.get(key) == value), Fraction())
    pairs = {}
    for key, vals in (("none", [None]), ("sign", [-1, 1]), ("site", SITES)):
        pairs[key] = [[float(mass(key, v, k)) for k in range(roots)] for v in vals]
    rule = lambda z: z["passes"][z["closer"]]
    return dict(sums=pairs, values={k: sum(map(max, v)) for k, v in pairs.items()},
                perfect=float(sum(Fraction(z["weight"])*max(z["passes"][:roots]) for z in cases)),
                local=float(sum(Fraction(z["weight"])*rule(z) for z in cases)))


def on_question(r, history):
    b, d = r["B"], r["B"]["D"]
    c, sent = (wire(r, d[k]) for k in ("received", "letter"))
    if c == sent or older(sent) != c or not prefix(b["split"]):
        return
    p = from_row(r)
    slot = prefix(b["split"])[0][0]
    tests = choices(sent)
    need(tests[:2] == [sent, c], "roots changed")
    expand = r["seed"] in (1276102, 1276116)
    if not expand:
        tests = tests[:2]
    cases, ignored = [], []
    try:
        for mode in SITES:
            x, u = p.field.deck("E", "diagnose")
            y, m = p.field.reveal(x[0], u[0], mode)
            need(prefix(b[mode]) and prefix(b[mode])[0] == [slot, y[slot]], "first price changed")
            predictions = [old.heir.compile_word(w)(x[0, slot].tolist()) for w in tests]
            for sign in (-1, 1):
                weight = (1+sign*Fraction(float(m[slot])))/4
                need(0 < weight < 1, "impossible observation")
                closer = int((predictions[1]-sign)**2 < (predictions[0]-sign)**2)
                vals, others = [], []
                for i, root in enumerate(tests):
                    path = inquiry(p, d, b["reserve"], mode, c, lambda _: slot, lambda _: root, sign)
                    if sign == y[slot] and i < 2:
                        orig = b[mode]["DC"[i]]
                        # E only receives D. Its selected root must match the old input.
                        e = path["E"].copy()
                        e["received"] = e.pop("selected")
                        need(e == orig["E"] and all(path[k] == orig[k] for k in ("F", "tails")),
                             "paid prefix did not reproduce actual E onward")
                    h = end(p, c, mode, path, both=False)
                    if sign == y[slot] and i < 2:
                        stored = history[mode]["DC"[i]]["read"]
                        need(h == dict(stored, tails=stored["tails"][:1]), "H replay changed")
                    vals.append(result(path, h))
                    others.append(result(path, end(p, c, mode, path, "copy", both=False)))
                def outcome(v):
                    return dict(site=mode, sign=sign, actual=int(y[slot]), weight=str(weight),
                                closer=closer, passes=[joint(a) for a in v], arms=v)
                cases.append(outcome(vals))
                ignored.append(outcome(others))
    finally:
        close(p)
    answer = dict(seed=r["seed"], slot=slot, value=expect(cases, 2), copy=expect(ignored, 2))
    if expand:
        answer.update(predictions=predictions, cases=cases, without=ignored,
                      larger=expect(cases, len(tests)), largerCopy=expect(ignored, len(tests)))
    return answer


def run():
    rows = load(BASE/"ledger.jsonl.gz")
    extra = load(BASE/"after.jsonl.gz")
    policy = book(rows[:256], "cash")[0]
    groups = {(x, y): [] for x in SITES for y in ("review", "ignore", "copy")}
    example, questions = {}, []
    for r, history in zip(rows[256:], extra[256:], strict=True):
        need(r["seed"] == history["seed"], "paired rows")
        alternatives(r, history, policy, groups, example)
        z = on_question(r, history)
        if z is not None:
            questions.append(z)
    return dict(original=compare(groups), witness=example, questions=questions)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, allow_nan=False))
