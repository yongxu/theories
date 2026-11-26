"""AI-written prospective predictions for the receiver-confirmed handoff study."""

from itertools import product


def cases():
    axes = {
        "world": ("intact", "swapped"),
        "repair": ("preserve", "spend"),
        "grant": (False, True),
        "reporting": (False, True),
        "urgent": (False, True),
        "ack_delay": (0, 1),
        "arm": ("local", "silenced", "periodic", "native"),
    }
    return [dict(zip(axes, values)) for values in product(*axes.values())]


def spec(case):
    quiet_due = 2 if case["urgent"] else 4
    commitments = [
        ("bootstrap", "bootstrap", False, 0, "restore initial service"),
        ("old-report", "old", True, 4, "deliver amended prior decision"),
        ("old-quiet", "old", False, quiet_due, "restore previously accepted credit"),
        ("new-quiet", "new", False, 4, "issue receipt for fresh application"),
        ("new-report", "new", True, 4, "confirm newly approved entitlement"),
    ]
    jobs = [
        {"id": job_id, "cohort": cohort, "reporter": reporter, "due": due, "payload": payload}
        for job_id, cohort, reporter, due, payload in commitments
    ]
    return {"jobs": jobs, "probe_truth": 1, "reporting": case["reporting"],
            "ack_delay": case["ack_delay"]}


def predict(case):
    """Predict from assigned conditions alone, before reading service or client state."""
    local_signal = case["reporting"] and case["repair"] == "preserve"
    dispatch_tick = None
    if case["world"] == "intact":
        dispatch_tick = 1
    elif case["grant"]:
        if local_signal and case["arm"] in ("local", "native"):
            dispatch_tick = 2
        elif case["arm"] in ("periodic", "native"):
            dispatch_tick = 3

    ack_tick = None if dispatch_tick is None else dispatch_tick + case["ack_delay"]
    met = []
    missed = []
    for job in spec(case)["jobs"]:
        tick = 0 if job["id"] == "bootstrap" else ack_tick
        if tick is not None and tick <= job["due"]:
            met.append(job["id"])
        else:
            missed.append(job)
    first_due = min((job["due"] for job in missed), default=None)
    return {
        "dispatch_tick": dispatch_tick,
        "ack_tick": ack_tick,
        "met_ids": sorted(met),
        "first_missed": sorted(job["id"] for job in missed if job["due"] == first_due),
        "all_met": not missed,
        "aggregate_forecast": dispatch_tick is not None and dispatch_tick <= 4,
    }
