"""Check the ledger without importing study, sender, work, or the training code."""
from collections import Counter
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

import score
from score import S, grade, first, need
from verify_room import Replay, np
from check_uses import close

HERE = Path(__file__).resolve().parent
DUE = 48*S


def check_post(path, counts):
    tails, invoice = path["tails"], path["return"]
    if not tails:
        need(invoice is None, "post after no G")
        return
    g = tails[0]
    ok = min(g["end"]) >= 16*S
    charge = 16*S if ok else 0
    paid = dict(g["bills"])["income"]
    need(invoice == dict(stage="return", start=g["end"], stop=None,
                         bills=[["postage", -charge]] if ok else [],
                         end=[v-charge for v in g["end"]], receipt=paid if ok else None),
         "unpaid or altered reply")
    counts["posted" if ok else "could not post"] += 1


def check_sequential(rep, f, live):
    """Use inequalities, not the original integer square root."""
    u, items = f["use"], f["bills"]
    prior = min(f["start"]) - (80+1)*512 - DUE
    need(prior >= 0 and f["stop"] is None, "missing margin")
    h = 2048 * prior + 1024 - prior % 2
    raw = rep.predictions("F", "act", f["letter"])[:, 0]
    _, y, m = rep.readings("F", "act", "split")
    a = u["actions"]
    need(len(a) == u["rows"] == 256, "truncated batch")
    num = 0
    for p, v, i in zip(raw, y, a, strict=True):
        t = round(S*float(p))
        cost = (S+abs(i))**2-S*S
        inc = S*S - (S*int(v)-i)**2
        need(type(i) is int and i*t >= 0 and abs(i) <= abs(t) and 8*cost <= h
             and (abs(i) == abs(t) or 8*((S+abs(i)+1)**2-S*S) > h),
             "position at wrong time or scale")
        h += inc if live else -cost
        need(h >= 0, "reserved amount used")
        num += inc
    paid = round(Fraction(num, 2048))
    need(items == [["select", -32*512], ["work", -48*512], ["feedback", -512],
                   ["income", paid]] and u["numerator"] == num and u["replay"] <= 1e-10,
         "unearned income")
    need(f["end"] == [v-81*512+paid for v in f["start"]] and min(f["end"]) >= DUE,
         "wallet error")
    close(math.fsum(m*m - (np.asarray(a)/S-m)**2)/256, u["quality"], "F actual")
    close(math.fsum(m*m - (raw-m)**2)/256, u["raw"], "F proposal")
    rep.counts["prefix decisions"] += len(a)


def trial(r, counts):
    rep = Replay(r, counts)
    rep.early.run()
    parents, vocab = r["parents"], r["lexicon"]
    for parent, side in zip(parents, "LR", strict=True):
        first.audit(parent, side, [1248*S], vocab)
    before = [t["end"][0] for t in parents]
    assembly = r["assembly"]
    for z in assembly.values():
        first.audit(z, "C", before, vocab)
    if assembly:
        ids = [t["letter"] for t in parents]
        other = assembly["stranger"]["heard"]
        need(assembly["learn"]["heard"] == ids and not assembly["unaided"]["heard"] and
             assembly["hideL"]["heard"] == [other[0], ids[1]] and
             assembly["hideR"]["heard"] == [ids[0], other[1]], "earlier withdrawal")
    c = assembly.get("learn")
    ready = bool(c and c["stop"] is None and 2*min(c["end"]) >= 304*S)
    need(ready == ("B" in r) and (ready and r["part"] == "test") == ("A" in r),
         "enrollment mismatch")
    if not ready:
        return
    root = c["letter"]

    def step(z, prev, word, stage, mode, extra, flip=False):
        need(grade.audit_step(z, prev["end"], word, stage, "cover", 1, extra, vocab),
             "not paid")
        if stage in ("D", "E"):
            rep.inquiry(z, mode, "cover", 1, extra)
        else:
            rep.review(z, mode, flip)
        rep.use(z, mode, "cover", root, extra, flip)

    def finish(path, e, word, mode, extra, style="cover"):
        f = path["F"]
        if style != "cover":
            left = min(e["end"]) - 80*512
            expected = "cover" if left < DUE else (
                "fixed" if left < DUE+512 or style == "fixed" else style)
            need(f["timing"] == expected, "changed timing")
            extra = 0 if expected == "cover" else 96
        if f.get("timing") in ("live", "late"):
            need(f["start"] == e["end"] and f["received"] == word and f["stage"] == "F",
                 "wrong F history")
            rep.review(f, mode, False)
            check_sequential(rep, f, style == "live")
        else:
            step(f, e, word, "F", mode, extra)
        need(len(path["tails"]) == 2*(min(f["end"]) >= DUE), "G eligibility")
        for i, g in enumerate(path["tails"]):
            step(g, f, f["letter"], "G", mode, 0, bool(i))
        check_post(path, counts)

    b = r["B"]
    d = b["D"]
    extra = 96 if 2*min(c["end"]) >= 400*S else 0
    need(b["reserve"] == extra, "wrong B reserve")
    step(d, c, root, "D", "split", extra)

    def onward(path, mode, letter, copy):
        e = path["E"]
        step(e, d, letter, "E", mode, extra)
        finish(path, e, e["letter"], mode, extra)
        need(copy == ("copy" in path), "wrong shadow")
        if copy:
            finish(path["copy"], e, letter, mode, extra)

    if r["part"] == "train":
        site, option = r["assigned"]
        need(set(b) == {"D", "reserve", "actual"}, "training observed a second assignment")
        onward(b["actual"], score.SITES[site], d["letter"] if option == "D" else root, True)
    else:
        a = r["A"]
        step(a["D"], c, root, "D", "split", 0)
        step(a["E"], a["D"], a["D"]["letter"], "E", "split", 0)
        for style in score.STYLES[:-1]:
            finish(a[style], a["E"], a["E"]["letter"], "split", 0, style)
        for mode in score.SITES:
            onward(b[mode]["D"], mode, d["letter"], False)
            onward(b[mode]["C"], mode, root, mode == "split")
        wrong = b["wrong"]["E"]["received"]
        alt = [vocab[j][1][0] for j in assembly["stranger"]["heard"]]
        need(vocab[wrong] == [1, [*alt, [2, 0, 1], [4, 0, 2, S]]], "not a stranger")
        onward(b["wrong"], "split", wrong, False)
    rep.world.deck.cache_clear()


def audit(path, saved):
    rows = score.load(path)
    expected = json.dumps(score.summarize(rows), indent=2, allow_nan=False) + "\n"
    need(expected == saved.read_text(), "wrong verdict")
    counts = Counter()
    assignments = np.random.default_rng([20261215, 71]).integers(2, size=(256, 2))
    for i, r in enumerate(rows):
        if i < 256:
            site, option = map(int, assignments[i])
            need(r["assigned"] == [site, "DC"[option]], "assignment drift")
        try:
            trial(r, counts)
        except Exception as exc:
            raise ValueError(f"seed {r['seed']}: {exc}") from exc
    print(len(rows), "histories", json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    audit(*(map(Path, sys.argv[1:]) if len(sys.argv) > 1 else
            (HERE / "ledger.jsonl.gz", HERE / "score.json")))
