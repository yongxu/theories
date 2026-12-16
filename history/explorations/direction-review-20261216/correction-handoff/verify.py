"""Independent replay of the paid choices, continuing with the upstream H and I auditor."""
from collections import Counter
import json
import math
from pathlib import Path
import subprocess

from original import BASE, ROOT, rows, require, using_original
import score

HERE = Path(__file__).resolve().parent
AUDIT = "f5862c4b6d5294268c816ef57aed9a4852893f59"


def auditor(folder):
    for path in ("check_uses.py", "verdict.py", "room/grade.py", "room/verify_room.py",
                 "questions/verify_questions.py", "questions/decide.py", "renewal/assess.py",
                 "renewal/check.py", "feedback/replay.py"):
        dest = folder / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(subprocess.check_output(["git", "show", f"{AUDIT}:{BASE}/{path}"], cwd=ROOT))
    import replay
    return replay


def opening(audit, reader, start, f, row):
    cash = f["end"][:]
    floor = [65536 if x >= 65536 and min(cash) >= 49152 else 49152 for x in cash]
    require(row["held"] == [v-49152 for v in floor], "ineligible reserve")
    empty = reader.words[f["letter"]] == b"[1,[[4,0]]]"
    paid = [v for k, v in f["bills"] if k == "income"]
    book = []

    def stop():
        old = audit.halt("live", cash, min(start)+49152, empty, paid, book)
        if old:
            return old
        if any(x < due+25088 for x, due in zip(cash, floor, strict=True)):
            return "refusal"
        return None

    for i, bill in enumerate(row["work"]):
        require(stop() is None, "work after refusal")
        room = min(x-due-25088 for x, due in zip(cash, floor, strict=True))
        x, y = reader.work(i, False)
        ticks = audit.np.array([round(1024*reader.read[f["letter"]](v)) for v in x.tolist()])
        require(bill == audit.receipt(ticks, y, room, "live"), "wrong premium, forecast or feedback")
        book.append(bill["income"])
        cash = [v-25088+book[-1] for v in cash]
        require(all(v >= d for v, d in zip(cash, floor, strict=True)), "reserve invaded")
    require(stop() is not None and stop() == row["stop"] and row["end"] == cash, "bad closing")
    reader.counts["jobs"] += len(book)


def review(reader, letter, x, y):
    predictions = [reader.read[letter](row) for row in x]
    losses = [math.fsum((a-b)**2 for a, b in zip(y, predictions, strict=True)), len(y),
              math.fsum((a+b)**2 for a, b in zip(y, predictions, strict=True))]
    code = json.loads(reader.words[letter])
    root = code[1][-1]
    for i in range(3 if root[0] == 0 else 1, len(root), 1 if root[0] == 0 else 2):
        root[i] *= -1
    reverse = json.dumps(code, separators=(",", ":")).encode()
    opts = [(reader.words[letter], "keep"), (b"[1,[[4,0]]]", "retire"), (reverse, "reverse")]
    return opts[min(range(3 if len(reverse) <= 2048 else 2), key=losses.__getitem__)]


def check_g(audit, reader, g, letter, base, cash, voter, rule):
    x, y, _ = reader.readings("G", "select", "twice")
    desired = review(reader, letter, x.tolist(), y.tolist())
    adjusted = cash[:]
    require(g["start"] == cash and g["stage"] == "G" and g["received"] == letter, "wrong letter")
    if voter is not None:
        phase = int(reader.phase == "flip")
        rng = audit.np.random.default_rng([reader.row["seed"], 20261213, 804, reader.row["rep"],
                                           phase, voter])
        extra = audit.source.settings(rng, 16, False)
        _, truth, _ = reader.signs(extra, rng.random((16, 2)), reader.phase)
        signs = [1 if u < .5 else -1 for u in rng.random(16)] if rule == "noise" else truth.tolist()
        other = review(reader, letter, extra.tolist(), signs)
        require(g["personal"] == dict(payer=voter, amount=16384, signs=signs,
                                      proposal=desired[1], opinion=other[1]), "wrong testimony or cost")
        if rule == "veto" and other[1] != desired[1]:
            desired = (b"[1,[[4,0]]]", "retire")
        if rule in ("reopen", "noise"):
            pooled = review(reader, letter, x.tolist()+extra.tolist(), y.tolist()+signs)
            if other[1] != desired[1]:
                desired = pooled
            # Post hoc check on finite-precision scores. Fixed 32 has the
            # same fee, payer and signs. Count rather than assume equality.
            if rule == "reopen":
                reader.counts["always read 32"] += 1
                reader.counts["different after pooling"] += int(desired != pooled)
        adjusted[voter] -= 16384
        reader.counts["personal"] += 1
    else:
        require("personal" not in g, "unexpected private charge")
    require(0 <= g["letter"] < len(reader.words) and
            (reader.words[g["letter"]], g["action"]) == desired, "wrong G decision")
    # Private payment precedes use. Moving it before the two fixed charges here
    # leaves exactly the same available funds and requires all three prepayments.
    require(min(adjusted) >= 49152, "advance from an unrealized gain")
    invoice = dict(g, start=adjusted)
    require(audit.assess.grade.audit_step(invoice, adjusted, letter, "G", "test", 1, 0,
                                          reader.row["lexicon"]), "G invoice")
    reader.use(invoice, "twice", "test", base, 0, False)
    reader.counts["G"] += 1


def check_minimum(start, end, payer, fee, retained_left):
    """Post hoc only. Orient the two accounts by who bought the evidence."""
    a, b = start[payer], start[1-payer]
    x, y = end[payer], end[1-payer]
    retained = retained_left if payer == 0 else -retained_left
    gain = y-b
    # The unreturned part raised one balance and lowered the other equally.
    require(x-a == gain-fee+2*retained, "unexplained change between accounts")
    miss = (b <= x < a and b <= y) or (a <= y < b and a <= x)
    if not retained:
        require(miss == (max(0, fee-(a-b)) <= gain < fee), "wrong fee interval")
    return miss


def check_tail(audit, readers, steps, cash, trial, voter=None, rule=None, retained_left=0):
    d, _, f = steps
    gs = trial["tails"]
    require(len(gs) == 2*int(min(f["end"]) >= 49152), "missing or invented G")
    for i, g in enumerate(gs):
        check_g(audit, readers[i], g, f["letter"], d["letter"], cash, voter, rule)
    enter = bool(gs) and all(x >= s for x, s in zip(gs[0]["end"], d["start"], strict=True))
    # Retrospective comparison only. H follows the unchanged-world branch.
    # The earlier equal-share shortcut can miss a deficit after a private fee.
    if gs and voter is not None:
        counts = readers[0].counts
        counts["paid same-world decisions"] += 1
        end = gs[0]["end"]
        miss = check_minimum(d["start"], end, voter, gs[0]["personal"]["amount"], retained_left)
        require(miss == (not enter and min(end) >= min(d["start"])), "wrong individual deficit")
        counts["unequal gains before fee" if retained_left else "fee interval checked"] += 1
        if miss:
            counts["false admissions by minimum"] += 1
            counts["false admissions by minimum / " + rule] += 1
    for branch, reader in zip(("later", "still"), readers[2:], strict=True):
        require(len(trial[branch]) == 2*int(enter), "false recovery or lost H")
        if enter:
            start = [v-16384 for v in gs[0]["end"]]
            h, i = trial[branch]
            ref = gs[0]["letter"]
            reader.handoff(h, "E", start, ref, ref)
            reader.handoff(i, "F", h["end"], h["letter"], ref)


def readers_for(lives, audit, prior, gates, cuts, row, counts):
    world = lives.World(row["seed"], row["rep"])
    require(prior["gates"]+[world.third] == gates and prior["cuts"]+[world.threshold] == cuts,
            "different change")
    require(row["lexicon"][:len(prior["lexicon"])] == prior["lexicon"], "changed letter")
    meta = dict(row, gates=gates, cuts=cuts)
    return [audit.Reader(world, meta, stage, counts) for stage in ("same", "flip", "third", "still")]


def main(lives, cases):
    audit = auditor(lives.HERE.parent)
    counts, records = Counter(), []
    for (prior, old), row in zip(cases, rows(HERE/"ledger.jsonl.gz"), strict=True):
        records.append(score.extract(prior, old, row))
        readers = readers_for(lives, audit, prior, old["gates"], old["cuts"], row, counts)
        steps = prior["trials"]["1/twice/test"]["steps"]
        opening(audit, readers[0], steps[0]["start"], steps[2], row)
        check_tail(audit, readers, steps, row["end"], row["unspent"])
        for who, arm in enumerate(row["parties"]):
            for rule, trial in arm.items():
                check_tail(audit, readers, steps, row["end"], trial, who, rule)
    require(score.results(records) == json.loads((HERE/"score.json").read_text()), "wrong endpoints")
    print(len(records), "matched continuations", dict(counts))


if __name__ == "__main__":
    using_original(main)
