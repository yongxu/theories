"""One already-paid envelope after withdrawal. No new settings or seeds."""
from collections import Counter
import json
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "room"))
import run as old
from run import heir, learn, np

PREFIX = "1/erase/reuse"
ARMS = ("retain", "delete", "stranger")
MODES = ("hold", "reverse", "erase", "split")
ZERO = learn.pack(learn.ZERO)


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _wrap(root):
    # Keep the child in the actual syntax. learn.affine would drop this edge.
    return learn.pack((4, 0, (root, 0)))


def _open(incoming):
    heir.compile_word(incoming)
    if incoming == ZERO:
        return None
    root = learn.unpack(incoming)[-1]
    _require(len(root) == 3 and root[:2] == (4, 0) and root[2][1] == 0,
             "expected one dormant reference")
    saved = root[2][0]
    heir.compile_word(learn.pack(saved))
    _require(incoming == _wrap(saved), "noncanonical envelope")
    return saved


def _envelopes(original, strangers):
    a, b = (learn.unpack(w)[-1] for w in strangers)
    decoy = (4, 0, ((2, a, b), learn.S))
    return {"retain": _wrap(learn.unpack(original)[-1]),
            "delete": ZERO, "stranger": _wrap(decoy)}


def _choose(incoming, x, y):
    """E sees 34 paid examples and a single byte string, never the arm or C."""
    _require(x.shape == (34, 40) and y.shape == (34,), "expected 20 + 14 examples")
    saved = _open(incoming)
    valid = x[20:], y[20:]
    action, candidate, stats = learn.together([], x[:20], y[:20], valid, "unaided")
    # The minimum among the three unaided choices precedes both recall choices.
    menu = {action: learn.unpack(candidate)[-1]}
    if saved is not None:
        menu.update(reuse=saved, reverse=(4, 0, (saved, -learn.S)))
    winner, outgoing, loss = learn.best(menu, *valid)
    stats["errors"].update(loss)
    return winner, outgoing, stats


def _continue(project, cash, incoming, mode, original):
    bank = old.Purse(cash, "E")
    bank.log["received"] = project.refer(incoming)
    try:
        bank.charge("train", 20)
        bank.charge("search", 30)
        bank.charge("select", 14)
        # No call to field.read: the last 30 outcomes are never revealed.
        inputs, noise = project.field.deck("E", "select")
        x = inputs[:34, 0].copy()
        y, _ = project.field.reveal(x, noise[:34, 0], mode)
        action, outgoing, stats = _choose(incoming, x, y)
        bank.log.update(action=action, stats=stats,
                        observed="".join("+" if s > 0 else "-" for s in y))
        # Only the cashier uses C to compute the retrospective same-answer bound.
        project.act(bank, outgoing, mode, original, 112, "cover")
    except old.End:
        return [bank.close()]
    e = bank.close()
    f, _ = old.Project.advance(project, e["end"], outgoing, "F", mode,
                               original, "cover", 1, 0)
    return [e, f]


def _reason(row):
    trial = row["trials"][PREFIX]
    if trial["route"] != "reuse":
        return "fallback"
    d = trial["steps"][0]
    if d["stop"] is not None:
        return "unpaid"
    if d["action"] != "retire":
        return "not_retired"
    return "eligible"


def branch(project, row):
    """Keep D's exact action, receipts and final balances. Replace only its mailing."""
    reason = _reason(row)
    if reason != "eligible":
        return dict(reason=reason)
    d = row["trials"][PREFIX]["steps"][0]
    sent = {i: b for b, i in project.words.items()}
    original = sent[d["received"]]
    _require(d["received"] == row["assembly"]["learn"]["letter"]
             and sent[d["letter"]] == ZERO and d["use"]["total"] == 0
             and d["bills"][-1] == ["transmit", -32*512], "not a paid withdrawal")
    others = [sent[i] for i in row["assembly"]["stranger"]["heard"]]
    envelopes = _envelopes(original, others)
    trials = {f"{mode}/{arm}": _continue(project, d["end"], envelopes[arm], mode, original)
              for mode in MODES for arm in ARMS}
    return dict(reason=reason, trials=trials)


def _settled(t):
    _require(t["stop"] is None, "protected reader failed")
    e = t["stage"] == "E"
    costs = [("train", 20), ("search", 30), ("select", 14)] if e else [("select", 32)]
    bills = [[k, -512*n] for k, n in costs + [("work", 48)]]
    u = t["use"]
    _require(u["rows"] == 256 and u["numerator"] == u["total"]*1024**2, "unpriced output")
    room = min(t["start"]) - (224 if e else 80)*512
    limit = 2048*room + 1024 - room%2
    _require(room>=0 and u["r"]==room and 0<=u["c"]<=1024 and
             0<=u["loss"]<=limit and (u["next"] is None and u["c"]==1024 or
             u["c"]<1024 and limit<u["next"]), "exposure")
    bills.append(["income", round(u["total"] * 512)])
    if e:
        bills.append(["transmit", -32*512])
    cash = t["start"]
    for _, delta in bills:
        cash = [v + delta for v in cash]
        _require(min(cash) >= 0, "post-default activation")
    _require(t["bills"] == bills and t["end"] == cash, "changed balance")


def _audit(row):
    record = row.get("dormant")
    if record is None:
        _require(not row.get("trials"), "skipped D history")
        return "C_failed" if row.get("assembly") else "no_C"
    reason = _reason(row)
    _require(record["reason"] == reason, "wrong enrollment")
    if reason != "eligible":
        _require("trials" not in record, "ineligible history")
        return reason
    paths = record["trials"]
    _require(set(paths) == {f"{m}/{a}" for m in MODES for a in ARMS}, "missing arm")
    d = row["trials"][PREFIX]["steps"][0]
    words = [json.dumps(w, separators=(",", ":")).encode("ascii") for w in row["lexicon"]]
    _require(words[d["letter"]] == ZERO and d["use"]["total"] == 0 and
             d["received"] == row["assembly"]["learn"]["letter"], "wrong D")
    others = [words[j] for j in row["assembly"]["stranger"]["heard"]]
    mail = _envelopes(words[d["received"]], others)
    for m in MODES:
        reference = paths[f"{m}/delete"][0]
        for arm in ARMS:
            chain = paths[f"{m}/{arm}"]
            e = chain[0]
            _require(e["stage"] == "E" and e["start"] == d["end"]
                     and words[e["received"]] == mail[arm], "different D prefix")
            for t in chain:
                _settled(t)
            if "observed" in e:
                _require(e["bills"][:3] == [["train", -20*512], ["search", -30*512],
                                            ["select", -14*512]]
                         and len(e["observed"]) == 34 and e["observed"] == reference["observed"]
                         and e["stats"]["count"] == 860, "unmatched study")
                errors = e["stats"]["errors"]
                expected = ["retire", "refit", "new"]
                if arm != "delete":
                    expected.extend(("reuse", "reverse"))
                _require(set(errors) == set(expected) and e["action"] == min(expected, key=errors.get)
                         and all(errors[k] == v for k, v in reference["stats"]["errors"].items()),
                         "comparison changed")
                if e["action"] in ("reuse", "reverse"):
                    child = _open(mail[arm])
                    if e["action"] == "reverse":
                        child = (4, 0, (child, -learn.S))
                    _require(words[e["letter"]] == learn.pack(child), "wrong recalled program")
                if e["action"] == "retire":
                    _require(words[e["letter"]] == ZERO, "retained bet")
            if e["stop"] is None:
                _require(len(chain) == 2 and chain[1]["stage"] == "F"
                         and chain[1]["start"] == e["end"]
                         and chain[1]["received"] == e["letter"], "wrong F receipt")
            else:
                _require(len(chain) == 1, "continued after stop")
    return reason


def _paid(t):
    return t is not None and t["stop"] is None


def _cell(paths, mode, arm, i):
    chain = paths[f"{mode}/{arm}"]
    return chain[i] if i < len(chain) else None


def _wins(paths, mode):
    expected = "reuse" if mode == "hold" else "reverse"
    if paths[f"{mode}/retain"][0].get("action") != expected:
        return False
    for i in (0, 1):
        entries = [_cell(paths, mode, a, i) for a in ARMS]
        if not all(map(_paid, entries)):
            return False
        if not all(entries[0]["use"]["quality"] > t["use"]["quality"] + .05
                   for t in entries[1:]):
            return False
    return True


def summarize(rows):
    reasons, enrolled = Counter(), {}
    for row in rows:
        reason = _audit(row)
        reasons[reason] += 1
        if reason == "eligible":
            enrolled[row["seed"]] = row["dormant"]["trials"]
    by_mode = {}
    for mode in MODES:
        for arm in ARMS:
            for i, stage in enumerate("EF"):
                paid = {s: t for s, paths in enrolled.items()
                        if _paid(t := _cell(paths, mode, arm, i))}
                scores = {s: t["use"]["quality"] for s, t in paid.items()}
                stats = dict(completed=len(paid), actions=dict(Counter(t["action"]
                             for t in paid.values())), negative=[s for s, q in scores.items() if q < 0],
                             gain=math.fsum(scores.values()) / len(enrolled) if enrolled else None)
                if mode == "erase":
                    stats["misuse_rate"] = len(stats["negative"])/len(paid) if paid else None
                if mode == "split":
                    stats["no_split"] = [s for s, t in paid.items() if not t["use"]["newSplit"]]
                    stats["no_advantage"] = [s for s, t in paid.items()
                                             if scores[s] <= t["use"]["ceiling"] + .05]
                by_mode[f"{mode}/{arm}/{stage}"] = stats
    def ids(test):
        return [s for s, p in enrolled.items() if test(p)]
    hold = ids(lambda p: _wins(p, "hold"))
    reverse = ids(lambda p: _wins(p, "reverse"))
    abstained = ids(lambda p: p["erase/retain"][0].get("action") == "retire")
    complete = ids(lambda p: all(len(c) == 2 and all(map(_paid, c)) for c in p.values()))
    witnesses = [s for s in complete if s in hold and s in reverse and s in abstained]
    return dict(total=sum(reasons.values()), counts=dict(reasons), eligible=list(enrolled),
                hold=hold, reverse=reverse, abstained=abstained, complete=complete,
                witnesses=witnesses, passed=bool(witnesses), table=by_mode)
