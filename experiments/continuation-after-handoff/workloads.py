"""AI-written client fixtures frozen before the first SQLite target run."""

from hashlib import sha256


FAMILIES = {"journal": ("fifo_pair",), "sqlite": ("mixed_batch", "priority_burst")}


def jobs(family: str, budget: int):
    """Return externally offered work, independent of routing and controller."""
    if budget not in (2, 3):
        raise ValueError("budget must be 2 or 3")
    if family == "fifo_pair":
        prior, new = ["standard"], ["standard"]
    elif family == "mixed_batch":
        prior, new = ["maintenance", "appeal", "delivery"], ["appeal", "delivery"]
    elif family == "priority_burst":
        prior, new = ["urgent", "delivery", "appeal"], ["urgent", "delivery"]
    else:
        raise ValueError(f"unknown family {family!r}")

    def make(segment, index, klass, due):
        job_id = f"{family}/{segment}/{index}"
        payload = sha256(("job-content-v1:" + job_id).encode()).hexdigest()
        return {"id": job_id, "klass": klass, "payload": payload, "due": due}

    bootstrap = make("prior", 0, "bootstrap", 0)
    pending = [make("pending", i, klass, 1 if klass == "urgent" else budget)
               for i, klass in enumerate(prior)]
    fresh = [make("fresh", i, klass, budget) for i, klass in enumerate(new)]
    return bootstrap, pending, fresh
