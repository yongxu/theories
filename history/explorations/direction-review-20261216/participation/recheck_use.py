"""Read two sealed ledgers again. No new samples, policy search or change to a verdict.

Q compares squared errors. The second comparison fixes each of the 2,048
questions and compares probabilities of a correct choice against the empty
program. The hit counts use the original single draw on each question.
"""

from collections import Counter
from hashlib import sha256

from after import receive
from paid import CHECKS, device, np, require, study, verify_source, wire
from report import records
from second import PIN as SECOND
from turn import PIN as TURN


def compare_locations(apparatus, world, chosen):
    """Same input, probability law and squared distance. Only the five-point
    choice was actually taken. The free placement is a retrospective reading.
    """
    x, y, points, probs, _ = apparatus.unseen(world, False)
    estimate = wire.run(chosen, x, y)
    target = estimate / 2
    mean = (points * probs).sum(axis=1)
    truth = ((x @ apparatus.true(world, False)) * y).sum(axis=1)
    require(np.max(abs(mean - truth / 2)) < 1e-12, "mean of the five points")

    def risk(placement):
        return (abs(points - placement[:, None]) ** 2 * probs).sum(axis=1)

    empty = risk(np.zeros_like(target))
    free = risk(target)
    gain = 2 * (estimate.conj() * truth).real - abs(estimate) ** 2
    require(np.max(abs(empty - free - gain / 4)) < 1e-12, "free placement")
    fixed = []
    for program in (wire.EMPTY, chosen):
        j = wire.act(program, x, y, points)
        if program == chosen:
            nearest = abs(points - target[:, None]).argmin(axis=1)
            require(np.array_equal(nearest, j), "not a nearest point")
        k = (np.arange(len(points)), j)
        loss = risk(points[k])
        require(np.max(abs(loss - (3 - 5 * probs[k]))) < 1e-12, "fixed placement")
        fixed.append(loss.mean())
    print("risk (empty, use): plane", empty.mean(), free.mean(), "five", *fixed)


def read_uses(name, shift, pin):
    verify_source(f"{name.upper()}.zh.md", pin)
    ledger = records(name)
    require(ledger["protocol"] == pin and ledger["sources"] == CHECKS, name)
    accounts = {a["seed"]: a for a in ledger["openings"]}
    for trial in ledger["trials"]:
        a = accounts[trial["seed"]]
        (first,) = [r for r in a["records"] if r["world"] == trial["source"]]
        letter = receive(first, a["continued"]).letter
        apparatus = device(a["initial"]["key"], shift)
        for event in trial["children"]:
            world, step = event["world"], event["attempt"]
            old = event["uses"]["review"]
            require(sha256(letter).hexdigest() == step["incoming"], "wrong input")
            chosen = wire.rescale(letter, -1) if step["action"] == "flip" else letter
            if old["used"]:
                require(sha256(chosen).hexdigest() == step["outgoing"], "wrong output")
            else:
                chosen = wire.EMPTY

            # after.continue_from stores a digest of the actual choices, not the hit count.
            blank = study.final(apparatus, world, False, wire.EMPTY)
            used = study.final(apparatus, world, False, chosen)
            require(blank["count"] == used["count"] == 2048, "wrong batch")
            require(blank["file"] == used["file"], "different outcomes")
            require(blank["choices"] == event["uses"]["hold"]["digest"], "wrong default")
            require(used["choices"] == old["digest"], "different choices")
            q = study.assess(apparatus, world, False, chosen)
            require(abs(q - old["quality"]) < 1e-12, "different Q")

            delta = used["expected"] - blank["expected"]
            if world == "erase":
                probabilities = apparatus.unseen(world, False)[3]
                require(np.all(probabilities == 0.2) and delta == 0, "not uniform")
            if name == "second":
                rule = event["revision"]["issued"]
                require(old["used"] == rule["old"] and (not rule["again"] or old["used"]), name)
                stopped = old["used"] and not rule["again"]
            else:
                stopped = False
            if q < 0:
                if name == "second" and a["seed"] == 370:
                    compare_locations(apparatus, world, chosen)
                print(
                    a["seed"],
                    trial["source"],
                    world,
                    "n/a" if name == "turn" else ("stop" if stopped else "continue"),
                    f"{q:+.6f}",
                    used["expected"],
                    blank["expected"],
                    used["hits"],
                    blank["hits"],
                )
            # Include the input key: matching choices alone does not establish
            # that the same questions (including their probabilities) were used.
            batch = (a["initial"]["key"], shift, world)
            yield (
                batch,
                old["used"],
                stopped,
                (
                    step["outgoing"],
                    used["file"],
                    used["choices"],
                    blank["choices"],
                    q,
                    delta,
                    used["hits"] - blank["hits"],
                ),
            )


def sign(n):
    return "+" if n > 0 else "-" if n < 0 else "="


def summarize(rows, stopped=False):
    groups = {}
    counts, distinct = Counter(), Counter()
    for batch, active, stop, record in rows:
        if not (stop if stopped else active):
            continue
        q, p, h = record[-3:]
        # For a pause compare the default to the original action, in that order.
        result = (sign(q), sign(-p), sign(-h)) if stopped else (sign(q), sign(p))
        counts[result] += 1
        if batch in groups:
            require(groups[batch] == record, "different uses in batch", batch)
        else:
            groups[batch] = record
            distinct[result] += 1
    print("positions", counts.total(), counts, "batches", len(groups), distinct)
    changes = [abs(data[-2]) for data in groups.values() if data[-2] != 0]
    print("smallest nonzero absolute probability change", min(changes, default=None))


if __name__ == "__main__":
    print("start origin world extra-check Q p(use) p(empty) hits(use) hits(empty)")
    for name, shift, pin in [("turn", 8200, TURN), ("second", 9200, SECOND)]:
        rows = list(read_uses(name, shift, pin))
        print(name, len(rows), "uses (Q, probability change vs empty)")
        summarize(rows)
        if name == "second":
            print("stops (Q of original, probability change, hit count change vs original)")
            summarize(rows, stopped=True)
