"""Continue the old funded process after committing to *one* first diagnostic.

The caller chooses a row from the paid menu, never the sign. Only the
conditional enumeration supplies a forced sign, on an already bought row.
"""
import json
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE))
from study import Project, old, Purse, S, learn, np
from after import follow, post, samples, wire
from score import need


def choices(letter):
    """All distinct, individually executable roots from one received program."""
    old.heir.compile_word(letter)
    pool = []
    for term in reversed(learn.unpack(letter)):
        if term[0] in (0, 4):
            word = learn.pack(term)
            old.heir.compile_word(word)
            if word not in pool:
                pool.append(word)
    need(pool[0] == letter, "unexpected noncanonical sender")
    return pool


def resume(letter, budget, see, first):
    """Resume after the first menu. A negative slot keeps the old diagnosis."""
    opts = old.choice.hypotheses(letter)
    distinct = {}
    for key, term in opts.items():
        distinct.setdefault(learn.pack(term), (key, term))
    keys, terms = zip(*distinct.values(), strict=True)
    weights = np.full(len(terms), 1/len(terms))
    steps, stop = [], "limit"
    for i in range(12):
        if i == 0:
            x, j, sign = first
        else:
            fee = int(i % 8 == 0)
            if not budget.can(1 + fee):
                stop = "budget"
                break
            if fee:
                budget.pay("diagnose.menu", 1)
            x = see("diagnose", i)
        f = learn.reader(x)
        scores = .8 * np.array([f(t) for t in terms])
        prices = old.choice.worth(scores, weights)
        if i or j < 0:
            j = int(np.argmax(prices))
            if prices[j] <= 1:
                steps.append([j, round(float(prices[j]), 8), 0])
                stop = "price"
                break
            budget.pay("diagnose.read", 1)
            sign = see("diagnose", i, j)
        steps.append([j, round(float(prices[j]), 8), sign])
        weights *= 1 + sign*scores[:, j]
        weights /= np.sum(weights)
    action = keys[int(np.argmax(weights))]
    w = dict(zip(keys, map(float, weights), strict=True))
    log = dict(diagnose=dict(steps=steps, stop=stop, weights=w))
    if any(s for _, _, s in steps) and max(w.get("keep", 0), w.get("reverse", 0)) < .95:
        for n in (64, 48, 32, 24):
            if budget.can(n + n//8 + 28):
                budget.pay("study", n+n//8)
                picks = learn.select(letter, see("study", n), "seek")
                x, y = see("study", n, picks)
                budget.pay("search", 14)
                refit, new, _, stats = learn.propose(letter, x, y, "cover")
                log.update(study="".join(map(str, picks)),
                           observed="".join("+" if v > 0 else "-" for v in y), fit=stats)
                opts.update(refit=refit, new=new)
                fresh, last = old.choice.review(opts, budget, "confirm", see, False)
                log["confirm"] = last
                if any(s for _, _, s in last["steps"]):
                    action = fresh
                break
    return action, learn.pack(opts[action]), log


def inquiry(project, d, extra, mode, cw, choose_row, choose_root, forced=None):
    """Each callback sees strictly less than the experimenter."""
    cash = Purse(d["end"], "E")
    cash.log["received"] = d["letter"]
    budget = old.Allowance(cash, 1, 160 + extra)
    need(budget.can(2), "no room to ask")
    see = project.field.paid("E", mode)
    budget.pay("diagnose.menu", 1)
    x = see("diagnose", 0)
    j = choose_row(x.copy())
    need(type(j) is int and -1 <= j < len(x), "invalid menu choice")
    sign = None
    if j >= 0:
        budget.pay("diagnose.read", 1)
        sign = see("diagnose", 0, j) if forced is None else forced
        need(sign in (-1, 1), "invalid answer")
    else:
        need(forced is None, "no free reading")
    root = choose_root(sign)
    action, outgoing, log = resume(root, budget, see, (x, j, sign))
    cash.log.update(inquiry=log, proposal=action, action=action,
                    selected=project.refer(root))
    project.act(cash, outgoing, mode, cw, 112 + extra, "cover")
    e = cash.close()
    return dict(E=e, **project.finish(e["end"], outgoing, mode, cw, extra))


def from_row(r):
    p = Project(r["seed"])
    p.words = {wire(r, i): i for i in range(len(r["lexicon"]))}
    return p


def close(p):
    p.world.deck.cache_clear()
    p.field.deck.cache_clear()


def material(p, c):
    return dict(seed=p.world.seed, lexicon=[json.loads(w) for w in p.words],
                assembly={"learn": {"letter": p.words[c]}})


def copy_h(p, start, word, mode, flipped, sunk):
    """H can pay to open and use the program without testing it."""
    purse = Purse(start, "H")
    purse.charge("transmit", 32)
    if sunk:
        purse.charge("select", 16)
        x, u = samples(p.world.seed, flipped, 0)
        p.field.reveal(x, u, mode, flipped)  # read, discard
    purse.charge("work", 48)
    x, u = samples(p.world.seed, flipped, 1)
    raw = learn.reader(x)(learn.unpack(word)[-1])
    a, risk = old.choice.stake(raw, min(purse.cash))
    y, m = p.field.reveal(x, u, mode, flipped)
    purse.change("income", old.earnings(a/S, y))
    return dict(purse.close(), action="keep", use=dict(quality=old.quality(a/S, m), **risk))


def end(p, c, mode, path, rule="review", both=True):
    """No reporting on a mirror branch. H starts only from G's actual end."""
    need(rule in ("review", "ignore", "copy"), "unknown H")
    if not path["tails"]:
        return dict(end=path["F"]["end"], receipt=None, tails=[])
    g = path["tails"][0]
    start, letter = g["end"], g["letter"]
    data, h = material(p, c), []
    if min(start) >= (40 if rule == "copy" else 48)*S:
        for flipped in ((False, True) if both else (False,)):
            if rule == "review":
                h.append(follow(data, mode, start, letter, flipped))
            else:
                h.append(copy_h(p, start, wire(data, letter), mode, flipped, rule == "ignore"))
    cash, report = post(h[0]["end"] if h else start, dict(g["bills"])["income"])
    return dict(end=cash, receipt=report, tails=h)


def result(path, h):
    def outcome(entry):
        if not entry["tails"]:
            return None
        z = entry["tails"][0]
        return [z["use"]["quality"], dict(z["bills"])["income"], z["action"]]
    return dict(G=outcome(path), H=outcome(h), report=h["receipt"], end=h["end"])


def joint(z):
    return int(z["report"] is not None and all(z[k] and z[k][0] > .05 for k in "GH"))
