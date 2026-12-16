"""Audit temporary protection against the exact slack and arrears formulas in Lean."""
import json
from collections import Counter

from original import require, rows, using_original
from compare import compare, contrast
from verify import HERE, auditor, check_tail, readers_for


def price(cash, floor):
    x, y = [v-r for v, r in zip(cash, floor, strict=True)]
    if min(x, y) < 0 or x+y < 50176:
        return None
    if min(x, y) >= 25088:
        return 0, min(x, y)-25088
    m = min(x, y, (x+y-50176)//2)
    d = m+25088-min(x, y)
    require(d <= 25088 and d <= max(x, y)-25088-m, "no feasible offer")
    return (d if x < y else -d), m


def audit_jobs(audit, reader, steps, base, alt):
    d, _, f = steps
    cash = f["end"][:]
    floor = [49152+h for h in base["held"]]
    prior = [v for k, v in f["bills"] if k == "income"]
    history, moves = [], []
    empty = reader.words[f["letter"]] == b"[1,[[4,0]]]"
    def permitted():
        return (not empty and min(cash) < min(d["start"])+49152 and len(history) < 128
                and sum(history[-4:] or prior) > 0 and not (moves and moves[-1]["owed"])
                and price(cash, floor) is not None)

    for i, bill in enumerate(alt["work"]):
        require(permitted(), "ineligible renewal")
        offset, room = price(cash, floor)
        if not moves and not offset:
            require(bill == base["work"][i], "changed consented prefix")
        else:
            x, y = reader.work(i, False)
            ticks = audit.np.array([round(1024*reader.read[f["letter"]](row)) for row in x.tolist()])
            require(bill == audit.receipt(ticks, y, room, "live"), "wrong allocation or update")
            reader.counts["new jobs"] += 1
        j = bill["income"]
        # Nominal balances after equal cost and income. Any deficit is
        # precisely the unpaid part, carried by the other contributor.
        cash = [v+j-25088 for v in cash]
        if offset:
            iou = max(0, floor[0]-cash[0], floor[1]-cash[1])
            require(iou <= abs(offset), "lost more than the advance")
            moves.append(dict(index=i, offset=offset, owed=iou))
            cash = [cash[0]+(iou if offset > 0 else -iou),
                    cash[1]+(iou if offset < 0 else -iou)]
        require(all(v >= r for v, r in zip(cash, floor, strict=True)), "individual opportunity lost")
        history.append(j)
    require(not permitted() and cash == alt["end"], "unauthorized stop")
    require(moves == alt.get("advances", []) and bool(moves) == (base is not alt),
            "missing advance, repayment or refusal")
    if moves:
        require(moves[0]["index"] == len(base["work"]), "late request")
    reader.counts["advances"] += len(moves)


def main(lives, cases):
    audit = auditor(lives.HERE.parent)
    counts, all_rows = Counter(), []
    for (src, old), base, diff in zip(cases, rows(HERE/"ledger.jsonl.gz"),
                                      rows(HERE/"advance.jsonl.gz"), strict=True):
        all_rows.append(compare(src, old, base, diff))
        alt = base if diff.get("unchanged") else diff
        steps = src["trials"]["1/twice/test"]["steps"]
        readers = readers_for(lives, audit, src, old["gates"], old["cuts"], alt, counts)
        audit_jobs(audit, readers[0], steps, base, alt)
        if alt is base:
            continue
        require(alt["held"] == base["held"], "different eligibility")
        check_tail(audit, readers, steps, alt["end"], alt["unspent"])
        retained_left = sum(m["owed"] if m["offset"] > 0 else -m["owed"]
                            for m in alt["advances"])
        for who, (left, right) in enumerate(zip(base["parties"], alt["parties"], strict=True)):
            require(left.keys() == right.keys(), "missing or extra objections")
            for rule, trial in right.items():
                for old_g, g in zip(left[rule]["tails"], trial["tails"], strict=True):
                    require(g["personal"] == old_g["personal"], "new testimony on the same case")
                check_tail(audit, readers, steps, alt["end"], trial, who, rule, retained_left)
    require(contrast(all_rows) == json.loads((HERE/"contrast.json").read_text()), "wrong comparison")
    print(len(all_rows), "matched continuations", dict(counts))


if __name__ == "__main__":
    using_original(main)
