"""Retain the same candidate functions. Intervene only at the frozen decision."""
from collections import Counter
from dataclasses import astuple
import json
from pathlib import Path

from ask import gap, shape
from continuation import np, learn, choices, Project, close
from grade_trial import MODES, need, pairrow, read, record
from trial import prepare, stage, features
from replay_sample import regenerate
from audit_trial import evidence

HERE = Path(__file__).resolve().parent


def rewrite(w):
    root = learn.unpack(w)[-1]
    if root[0] != 4 or len(root) == 2:
        return None
    old, weight = root[2]
    signed = (3, old, old, 0)
    same = (3, signed, old, 0)
    try:
        text = learn.pack((*root[:2], (same, weight), *root[3:]))
    except ValueError:
        return None
    need(len(learn.unpack(text)) == len(learn.unpack(w))+2, "unexpected shared node")
    return text


def compare(row, model, counts, sums, examples):
    if not row.get("opened"):
        return
    prior = row["letter"].encode("ascii")
    changed = rewrite(prior)
    if changed is None:
        return
    old, new = choices(prior), choices(changed)
    need(old[1:] == new[1:], "different candidates")
    p = Project(row["seed"])
    try:
        x = p.field.paid("E", "split")("diagnose", 0)
        u, v = features(old, x), features(new, x)
        need(np.array_equal(u, v), "changed prediction")
        original = model.predict(shape(old), u)["full"]
        alternate = model.predict(shape(new), v)["full"]
        need(gap(shape(old), u) == gap(shape(new), v), "gap changed")
        counts["applicable"] += 1
        counts["programChange"] += int(original != alternate)
        counts["slotChange"] += int(original.slot != alternate.slot)
        if original == alternate:
            return
        packet = prepare(p)
        need(old == packet[4], "wrong envelope")
        for mode in MODES:
            e = row[mode]
            need(tuple(e["actions"]["full"][:3]) == astuple(original), "different frozen rule")
            before = record(e, "full")
            def alternate_rule(form, menu):
                need(np.array_equal(menu, v), "wrong paid menu")
                return dict(edited=alternate)
            after_event, _, _ = stage(p, packet, mode, alternate_rule, True)
            after = record(after_event, "edited")
            a, b = e["actions"]["full"], after_event["actions"]["edited"]
            counts["rootChange"] += int(a[4] != b[4])
            counts["readChange"] += int(a[1:3] != b[1:3])
            if a[0] == b[0] and a[4] == b[4]:
                need(before == after, "alternative interfered after restoration")
            z, t = pairrow(before), pairrow(after)
            for k in ("Gpost", "Hpost", "pair", "left", "right", "next"):
                sums[k] += t[k]-z[k]
                counts[k+"Up"] += int(t[k] > z[k])
                counts[k+"Down"] += int(t[k] < z[k])
            if z["pair"] != t["pair"]:
                examples.setdefault("up" if t["pair"] else "down",
                                    dict(seed=row["seed"], mode=mode, was=a, now=b,
                                         before=before, after=after))
    finally:
        close(p)


def run():
    train, test = read(HERE/"trials.jsonl.gz")
    model = regenerate(train)["G"].freeze()
    counts, sums, examples = Counter(), Counter(), {}
    for row in test:
        compare(row, model, counts, sums, examples)
    return dict(counts=counts, sums=sums, examples=examples)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, allow_nan=False))
