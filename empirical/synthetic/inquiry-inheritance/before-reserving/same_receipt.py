"""Small counterexamples in already observed settings. Change one H sign only."""
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from score import S, SITES, book, gpass, load, group, need
from verify_room import heir
from audit_after import Reader

HERE = Path(__file__).resolve().parent


def alternatives(r, case, rep):
    current = case["read"]
    h = current["tails"][0]
    program = rep.words[h["received"]]
    x, labels, means = rep.readings("H+", "select", "split")
    need(labels.tolist() == h["signs"] and (abs(means) < 1).all(), "unsupported evidence")
    hits = []
    for j in range(len(labels)):
        candidate = labels.copy()
        candidate[j] *= -1
        word, action = heir.review(program, x.tolist(), candidate.tolist())
        if action != "retire":
            continue
        need(word == b"[1,[[4,0]]]", "nonzero retired output")
        # The same H still pays for all readings and all uses. On every
        # realization zero work income leaves exactly the fixed fees due.
        available = [w-48*S for w in h["start"]]
        if min(available) < 16*S:
            continue
        income = dict(h["bills"])["income"]
        if income == 0:
            continue
        before = current["end"]
        after = [w-16*S for w in available]
        need(before == [w+income for w in after], "unexpected change of fees")
        hits.append(dict(seed=r["seed"], signIndex=j, original=int(labels[j]),
                         report=current["receipt"], newReportChoices=[income, 0],
                         ends=[before, after]))
    return hits


def ceilings(original, extension, policy):
    """Only pay for H where H was actually used. No new draws or new actors."""
    groups = {}
    for r, record in zip(original, extension, strict=True):
        if "B" not in r:
            continue
        if "assigned" in r:
            paths = [("training", SITES[r["assigned"][0]], record["actual"])]
        else:
            paths = [(mode, mode, record[mode][policy[f"{i}/{group(r)}"]])
                     for i, mode in enumerate(SITES)]
        for name, mode, path in paths:
            active = [o for o in ("post", "read") if path[o]["tails"]]
            if not active:
                continue
            reader = Reader(r, Counter())
            m = reader.readings("H+", "act", mode)[2]
            reader.world.deck.cache_clear()
            # Preserve each supplied binary64 value exactly from here on.
            limit = 512*sum(Fraction(float(x))**2 for x in m)+Fraction(1, 2)
            for order in active:
                h = path[order]["tails"][0]
                # Feedback.cap bounds any solvent single-block income, even
                # if every sign is favorable. Recompute from the lesser wallet.
                cap = min(h["start"])-48*S
                need(cap == h["use"]["r"], "wrong amount left for work")
                groups.setdefault(name+"/"+order, []).append((limit, r["seed"], cap))
    return {k: dict(count=len(v), maximum=float(max(v)[0]), seed=max(v)[1],
                    overFeeBeforeCap=[[i, cap] for x, i, cap in v if x >= 48*S],
                    jointMaximum=float(max(min(x, cap) for x, i, cap in v)),
                    notExcluded=[i for x, i, cap in v if min(x, cap) >= 48*S])
            for k, v in groups.items()}


def two_letters(r, history):
    """After discovering 1276154, cross the same H sign with BOTH earlier choices."""
    from after import old, np, read, post, Purse

    rep = Reader(r, Counter())
    x, labels, _ = rep.readings("H+", "select", "split")
    inputs, y, m = rep.readings("H+", "act", "split")
    need(int(labels[1]) == -1, "wrong second sign")
    base = read(rep.words[r["assembly"]["learn"]["letter"]], inputs)
    answer = {}
    for sign in (-1, 1):
        signs = labels.copy()
        signs[1] = sign
        cases = {}
        for letter in "CD":
            g = r["B"]["split"][letter]["tails"][0]
            logged = history["split"][letter]["read"]
            h, reverse = logged["tails"]
            need(h["signs"] == labels.tolist() and h["start"] == g["end"] and
                 h["received"] == g["letter"], "wrong common experiment")
            cash = Purse(g["end"], "H")
            cash.charge("transmit", 32)
            cash.charge("select", 16)
            word, choice = heir.review(rep.words[g["letter"]], x.tolist(), signs.tolist())
            cash.charge("work", 48)
            p, _ = old.effective(read(word, inputs), min(cash.cash), "cover")
            profit = old.earnings(p, y)
            cash.change("income", profit)
            stats = dict(quality=old.quality(p, m),
                         ceiling=float(np.mean(((m[::2]+m[1::2])/2)**2)),
                         oldSplit=int(np.count_nonzero(base[::2] != base[1::2])),
                         newSplit=int(np.count_nonzero(p[::2] != p[1::2])))
            passed = gpass({"tails": [dict(action=choice, use=stats, stop=None), reverse]})
            done, orig = post(cash.cash, dict(g["bills"])["income"])
            same, revised = post(cash.cash, profit)
            need(same == done and revised is not None and orig == logged["receipt"],
                 "new information took another budget or G's message changed")
            if sign == -1:
                need(cash.close()["bills"] == h["bills"] and choice == h["action"]
                     and passed == gpass(logged) and done == logged["end"], "baseline drift")
            cases[letter] = dict(choice=choice, passH=passed, original=orig,
                                 instead=revised, end=done)
        answer[str(sign)] = cases
    rep.world.deck.cache_clear()
    return answer


def run(original, extension):
    policy = book(original[:256], "cash")[0]
    amounts = {}
    cases, hits = [], []
    for site, mode in enumerate(SITES):
        for order in ("post", "read"):
            stats = Counter()
            for row, record in zip(original[256:], extension[256:], strict=True):
                if "B" not in row:
                    continue
                path = record[mode][policy[f"{site}/{group(row)}"]]
                entry = path[order]
                if not entry["tails"]:
                    continue
                h = entry["tails"][0]
                change = h["end"][0]-h["start"][0]
                stats["starts"] += 1
                stats["net"] += change
                stats["nonnegative"] += change >= 0
                stats["positiveWork"] += dict(h["bills"])["income"] > 0
                if site == 0 and gpass(entry):
                    stats["passed"] += 1
                    stats["passedNet"] += change
                    stats["passedNonnegative"] += change >= 0
                    if order == "read" and path["g"] and entry["receipt"] is not None:
                        cases.append(row["seed"])
                        rep = Reader(row, Counter())
                        hits.extend(alternatives(row, path, rep))
                        rep.world.deck.cache_clear()
            amounts[mode+"/"+order] = stats
    i = next(i for i, row in enumerate(original) if row["seed"] == 1276154)
    return dict(money=amounts, cases=cases, witnesses=hits,
                twoLetters=two_letters(original[i], extension[i]),
                ceilings=ceilings(original, extension, policy))


if __name__ == "__main__":
    results = run(load(HERE/"ledger.jsonl.gz"), load(HERE/"after.jsonl.gz"))
    print(json.dumps(results, indent=2, allow_nan=False))
