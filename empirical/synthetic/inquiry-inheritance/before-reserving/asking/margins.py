"""Is the same-meaning rewrite changing a strict choice or breaking a tie?"""
from collections import Counter
import json
from pathlib import Path

from ask import shape, odd_features
from audit_trial import evidence
from continuation import np, learn, Project, choices, close
from grade_trial import MODES, read, need
from replay_sample import regenerate
from rewrite import rewrite
from trial import features

HERE = Path(__file__).resolve().parent
EPS = 1e-10


def erase(node):
    if node[0] in (0, 1):
        return node
    if node[0] == 4:
        return (4, node[1], *((erase(t), k) for t, k in node[2:]))
    a, b = erase(node[1]), erase(node[2])
    if node[0] == 3 and a[0] == 3 and a[2:] == (b, node[3]):
        return a[1]
    return (node[0], a, b, *node[3:])


def canonical(w):
    return learn.pack(erase(learn.unpack(w)[-1]))


def stats(m, f, table):
    mean = f @ m.asked
    signed = np.array([odd_features(f, t) @ m.signed for t in table])
    values = np.stack([(mean-signed)/2, (mean+signed)/2])
    bids = values.max(axis=-1).sum(axis=0)
    pick = m.predict(f, table)["full"]
    j = pick.slot
    if j < 0:
        return dict(slot=-1, roots=[pick.minus]*2, gap=float(max(f @ m.plain)-max(bids)),
                    rootGap=[float(np.diff(np.sort(f @ m.plain))[-1])]*2,
                    bids=bids.tolist(), plain=float(max(f @ m.plain)))
    return dict(slot=j, roots=[pick.minus, pick.plus],
                gap=float(max(bids) - max(max(f @ m.plain), np.sort(bids)[-2])),
                rootGap=np.diff(np.sort(values[:, j, :]), axis=-1)[:, -1].tolist(),
                bids=bids.tolist(), plain=float(max(f @ m.plain)))


def run():
    train, test = read(HERE/"trials.jsonl.gz")
    agent = regenerate(train)["G"].freeze()
    counts = Counter()
    first = None
    gap = float("inf")
    for r in test:
        if not r.get("opened"):
            continue
        w = r["letter"].encode("ascii")
        rewritten = rewrite(w)
        if not rewritten:
            continue
        p = Project(r["seed"])
        try:
            old, new = choices(w), choices(rewritten)
            x = p.field.paid("E", "split")("diagnose", 0)
            f, g = shape(old), shape(new)
            table = features(old, x)
            v = features(new, x)
            need(np.array_equal(table, v) and np.array_equal(f[1:], g[1:]) and
                 np.array_equal(f[0, :3], g[0, :3]) and g[0, 3]-f[0, 3] == .25,
                 "changed more than length")
            need(canonical(w) == canonical(rewritten) == w, "failure to restore")
            need(choices(canonical(rewritten)) == old, "changed roots after simplification")
            counts["recovered"] += 1
            a, b = stats(agent, f, table), stats(agent, g, table)
            if a["slot"] == b["slot"]:
                continue
            counts["changed"] += 1
            delta = min(a["gap"], b["gap"])
            if delta > EPS:
                counts["strict"] += 1
                gap = min(gap, delta)
            else:
                counts["nearTie"] += 1
            _, _, answers = evidence(r)
            for mode in MODES:
                def root(item):
                    j = item["slot"]
                    s = int(j != -1 and answers[mode][j] == 1)
                    return item["roots"][s], item["rootGap"][s]
                (aa, da), (bb, db) = root(a), root(b)
                if aa != bb:
                    counts["switch"] += 1
                    counts["strictSwitch"] += int(min(delta, da, db) > EPS)
            if first is None:
                first = dict(seed=r["seed"], before=a, after=b, reading=answers,
                             predictions=table.tolist())
        finally:
            close(p)
    return dict(counts=counts, smallestStrict=gap, first=first)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, allow_nan=False))
