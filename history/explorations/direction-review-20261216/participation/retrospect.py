"""Post hoc attacks on our replacement rule. Choices are not fitted to new data."""

from collections import Counter
import gzip
import json
from statistics import median

from paid import HERE, require, strict, inherited, perform, wire, sha256
from reader import FIXED
from challenge import PLAN, PAIR, value
import ask


def load(name):
    with gzip.open(HERE / (name + ".json.gz")) as f:
        return json.load(f)


def compare(diffs):
    diff = [v for _, v in diffs]
    top = sorted(diffs, key=lambda x: -x[1])[:3]
    return dict(
        win=sum(v > 0 for v in diff),
        tie=diff.count(0),
        loss=sum(v < 0 for v in diff),
        total=sum(diff),
        worst=min(diff),
        median=median(diff),
        top=top,
        subtotal=sum(v for _, v in top),
    )


def head_to_head(data):
    trials = data["trials"]
    old = data["development"]["evidence"]["net"]
    previous = max(FIXED, key=old.get)
    overall = max(FIXED, key=data["summary"]["all"]["evidence"]["net"].get)
    gates = {
        r: compare([(t["seed"], t["net"][r] - t["best"]) for t in trials]) for r in (*FIXED, "BL")
    }
    opponents = {
        r: compare([(t["seed"], t["net"]["BL"] - t["net"][r]) for t in trials])
        for r in (*FIXED, "LB")
    }
    by_seed = patterns(trials)
    return dict(
        previous=previous,
        overall=overall,
        opponents=opponents,
        gates=gates,
        patterns=sum(s["patterns"] > 1 for s in by_seed.values()),
        distinct=sum(not s["copies"] for s in by_seed.values()),
        bySeed=by_seed,
    )


def patterns(trials):
    by_seed = {}
    for t in trials:
        rows = t["records"]
        # Remove differences that do not change the action, program or account.
        pattern = {tuple(rows[i]["policy"] for i in p[:3]) for p in t["paths"]["BL"]}
        remaining = set(FIXED)
        for i, path in enumerate(t["paths"]["BL"]):

            def observable(k):
                e = rows[k]
                return (e["action"], e["end"], e["outgoing"], e["receipt"])

            for r in remaining.copy():
                if any(
                    observable(a) != observable(b)
                    for a, b in zip(path, t["paths"][r][i], strict=True)
                ):
                    remaining.remove(r)
            if not remaining:
                break
        by_seed[t["seed"]] = dict(
            balance=t["balance"],
            patterns=len(pattern),
            copies=sorted(remaining),
            delta=t["net"]["BL"] - t["best"],
        )
        require(not remaining or t["net"]["BL"] <= t["best"], "copied despite strict gain")
    return by_seed


def split(data):
    """Exact paired differences, not effects conditional on post-treatment selection."""
    breakdown = {}
    empty = sha256(wire.EMPTY).hexdigest()
    for cohort in ("all", "at352"):
        counts, net = Counter(), Counter()
        for t in data["trials"]:
            if cohort == "at352" and t["balance"] != 352:
                continue
            for _, batch, leave in t["histories"]:
                for i, j in zip(batch, leave, strict=True):
                    x, y = t["records"][i], t["records"][j]
                    low_x, low_y = x["start"] < 320, y["start"] < 320
                    if low_x != low_y:
                        key = "differentWindow"
                    elif not low_x:
                        key = "bothHigh"
                    else:
                        cash = x["start"] == y["start"]
                        same = x["incoming"] == y["incoming"]
                        alive = (x["incoming"] == empty) == (y["incoming"] == empty)
                        key = (
                            ("sameCash" if cash else "diffCash")
                            + "."
                            + ("sameLetter" if same else "diffLetter" if alive else "diffLife")
                        )
                    counts[key] += 1
                    net[key] += value(y) * low_y - value(x) * low_x
        gross = data["summary"][cohort]["totals"]
        require(sum(net.values()) == gross["leave"]["net"] - gross["batch"]["net"], "accounting")
        breakdown[cohort] = dict(counts=counts, net=net)
    return breakdown


def forty_eight():
    t, _, _, _ = ask.context(48, 0)
    key = t["initial"][2]["key"]
    trials = {}
    for policy in ("batch", "full", "leave"):
        for order in ("forward", "reverse"):
            for price in (0, 1):
                events = [(200, 0, "mix"), (300, 2, "mixflip")]
                if order == "reverse":
                    events.reverse()
                state = inherited(t["continued"][2])
                trace = []
                for j, (shift, loss, mode) in enumerate(events):
                    state, r = perform(
                        state, PLAN, PAIR, loss, price, j == 0, policy, key, shift, mode
                    )
                    trace.append(
                        dict(
                            shift=shift,
                            action=r["action"],
                            fee=r["fee"],
                            end=r["end"],
                            passed=strict(r),
                            read=32 * len(r["receipt"]),
                        )
                    )
                trials[f"{policy}.{order}.{price}"] = trace
    return trials


def run():
    return dict(
        gate=head_to_head(load("readback")), split=split(load("challenge")), replay=forty_eight()
    )


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True, indent=2))
