"""A second reader inherits the first reader's *remaining* audit rights.
The second reader can ask a new question and, separately, verify the veto.
"""

from hashlib import sha256
import json

from appeal import EMPTY, catalogue, first_reader, prefix, provision, require, verify_source, wire
from gate import revise
from retrospect import load

PIN = "1b08a740c8d94ed12ec4699b463d64c33ad19dd8d0195360949620a2086aa7e0"


def audit_letter(row):
    action, letter, sent, q = row
    if action == "retire":
        return "stopped", None
    ok = sent != EMPTY and ((action == "flip") == (letter != sent))
    actual = q["flip" if action == "flip" else "keep"]
    return ("passed" if ok and actual > q["retire"] else "counterexample"), actual - q["retire"]


def second(public, fetch, price=1):
    high = [(cash, -i) for i, cash, live in public if cash >= 320 and live]
    if not high:
        return dict(seed=None, findings=[], ruling="undetermined", decisions="undetermined")
    seed = -max(high)[1]
    findings = []
    for event in range(price, 8, 2):
        record = fetch(seed, event)
        if record is None:
            break
        conclusion, gap = audit_letter(record)
        findings.append((event, record[0], conclusion, gap))

    def rule(only):
        observed = [
            f[2] for f in findings if f[2] != "stopped" and (not only or f[1] != "unresolved")
        ]
        if "counterexample" in observed:
            return "refuted"
        return "checked portion only" if observed and len(findings) >= 2 else "undetermined"

    return dict(seed=seed, findings=findings, ruling=rule(False), decisions=rule(True))


def full_receipts(trials):
    records = {}
    for t in trials:
        if t["balance"] < 320 or t["continued"]["E"]["report"].encode() == wire.EMPTY:
            continue
        for event in range(8):
            r = prefix(t, "BBB", [event])
            sent = t["continued"]["E"]["report"].encode()
            expected = (
                wire.rescale(sent, -1)
                if r["action"] == "flip"
                else wire.EMPTY
                if r["action"] == "retire"
                else sent
            )
            require(
                sha256(expected).hexdigest() == r["outgoing"]
                and sha256(sent).hexdigest() == r["incoming"],
                "bad bytes",
            )
            records[t["seed"], event] = (
                r["action"],
                r["incoming"],
                r["outgoing"],
                r["assessment"]["quality"],
            )
    return records


def pass_on(public, table, full, amount, mode="receipts", price=1):
    """Two roles, one declining account. A reader who gets just the conclusion
    must buy the evidence again to exercise an independent right of appeal."""
    prior = first_reader(
        public,
        table,
        amount if mode != "hold" else 0,
        efficient=mode != "naive",
        reserve=4 if mode == "reserve" else 0,
        allowed=mode != "sealed",
    )
    if mode == "hold":
        prior["left"] = amount
    inherited = {} if mode == "conclusion" else {(i, e): (b, v) for i, e, b, v in prior["receipts"]}
    # Second reader verifies using the evidence actually sent. A fresh lookup
    # is charged only for a missing receipt. The first reader does not get a refund.
    check = first_reader(
        public,
        table,
        prior["left"],
        inherited=inherited,
        allowed=mode not in ("hold", "sealed"),
        reserve=4 if mode == "reserve" else 0,
    )
    balance = check["left"]

    def fetch(i, e):
        nonlocal balance
        if balance == 0 or mode == "sealed":
            return None
        balance -= 1
        return full[i, e]

    answer = second(public, fetch, price)
    total = prior["paid"] + check["paid"] + len(answer["findings"])
    require(total + balance == amount, "unpaid re-check")
    certified = check["result"]["ruling"]
    return dict(
        supplied=amount,
        firstPaid=prior["paid"],
        recheck=check["paid"],
        balance=balance,
        first=prior["result"]["ruling"],
        second=certified,
        trial=answer,
        decision=revise(certified, mode != "noAuthority"),
    )


MODES = ("receipts", "conclusion", "sealed", "noAuthority", "reserve", "hold", "naive")


def run():
    verify_source("HEIR.zh.md", PIN)
    trials = load("readback")["trials"]
    bundle = catalogue(trials), provision(trials), full_receipts(trials)
    sweep, threshold = {}, {}
    for mode in MODES:
        runs = [pass_on(*bundle, n, mode) for n in range(257)]
        sweep[mode] = runs

        def passes(item):
            return item["decision"] == "reopen comparison" and len(item["trial"]["findings"]) == 4

        threshold[mode] = next((x["supplied"] for x in runs if passes(x)), None)
    # Not provided to either reader. Checks how far the small sample travels.
    outsiders = {"retained": [], "explicit": []}
    for key, record in bundle[2].items():
        finding, _ = audit_letter(record)
        if finding == "counterexample":
            outsiders["retained"].append(key)
            if record[0] != "unresolved":
                outsiders["explicit"].append(key)
    return dict(
        threshold=threshold,
        at32={k: v[32] for k, v in sweep.items()},
        free=pass_on(*bundle, 32, price=0),
        sweep=sweep,
        outside=outsiders,
        high_records=len(bundle[2]),
    )


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
