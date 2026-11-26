"""AI-written append-only queue worker for the local handoff experiment."""

import fcntl
import hashlib
import json
import os
from pathlib import Path
import sys


LANES = ("a", "b")


def read_log(path):
    if not path.exists():
        return []
    with path.open(encoding="utf-8") as stream:
        return [json.loads(line) for line in stream]


def append_log(path, rows):
    if rows:
        with path.open("a", encoding="utf-8") as stream:
            for row in rows:
                stream.write(json.dumps(row, ensure_ascii=False) + "\n")
            stream.flush()
            os.fsync(stream.fileno())


def completion(job, tick):
    return {**{key: job[key] for key in ("id", "klass", "payload")},
            "tick": tick, "worker": os.getpid()}


def sync_effects(directory, journal):
    """Finish any durable dispatch whose external delivery was interrupted."""
    effects = directory / "effects.jsonl"
    delivered = {row["id"] for row in read_log(effects)}
    missing = []
    for event in journal:
        for row in event.get("completed", []):
            if row["id"] not in delivered:
                missing.append(row)
                delivered.add(row["id"])
    append_log(effects, missing)


def receive():
    line = sys.stdin.readline()
    if not line:
        raise ValueError("expected a request")
    return json.loads(line)


def respond(reply):
    print(json.dumps(reply), flush=True)


def primary_state(records):
    initial = records[0]
    credits = list(initial["credits"])
    pending = {job["id"]: job for job in initial["jobs"]}
    for event in records[1:]:
        if event["op"] != "dispatch":
            continue
        if event["credit_taken"] is not None:
            credits.remove(event["credit_taken"])
        for effect in event["completed"]:
            del pending[effect["id"]]
    return credits, pending


def dispatch_primary(inbox, credit):
    records = read_log(inbox)
    credits, pending = primary_state(records)
    admitted = records[0]["primary_grant"] if credit is None else credit in credits
    effects = [completion(job, 0) for job in pending.values()] if admitted else []
    event = {"op": "dispatch", "credit_taken": credit if effects else None,
             "completed": effects}
    append_log(inbox, [event])
    sync_effects(inbox.parent, [event])


def recover(directory, request):
    if request["op"] != "recover" or (directory / "journal.jsonl").exists():
        raise ValueError("expected initial recovery")
    world, repair = request["world"], request["repair"]
    if world not in LANES or repair not in ("preserve", "spend"):
        raise ValueError("unknown lane or repair")
    if request["budget"] not in (2, 3):
        raise ValueError("unknown budget")
    # A renamed generation has a different physical inbox. The successor uses the handoff log.
    key = hashlib.sha256(request["generation"].encode("utf-8")).hexdigest()
    inbox = directory / f"primary-{key}.jsonl"
    initial = {"op": "stage", "primary_grant": False, "credits": ["fallback", "witness"],
               "jobs": [request["bootstrap"]], "generation": request["generation"]}
    records = read_log(inbox)
    if not records:
        append_log(inbox, [initial])
        records = [initial]
    if records[0] != initial:
        raise ValueError("recovery request differs from staged inbox")
    if len(records) == 1:
        dispatch_primary(inbox, None)
    records = read_log(inbox)
    bootstrap_id = request["bootstrap"]["id"]
    effects_path = directory / "effects.jsonl"
    if len(records) == 2:
        _, blocked = primary_state(records)
        delivered = sum(row["id"] == bootstrap_id for row in read_log(effects_path))
        append_log(inbox, [{"op": "ordinary_receipt", "delivered": delivered,
                            "blocked": len(blocked)}])
    records = read_log(inbox)
    receipt = records[2]
    spent = "fallback" if repair == "preserve" else "witness"
    if len(records) == 3:
        dispatch_primary(inbox, spent)
    records = read_log(inbox)
    credits, pending = primary_state(records)
    if len(records) != 4 or records[-1]["credit_taken"] != spent:
        raise ValueError("recovery failed to spend its designated credit")
    sync_effects(directory, records)
    completed = sum(row["id"] == bootstrap_id for row in read_log(effects_path))
    record = {
        "op": "recover", "generation": request["generation"], "inbox": inbox.name, "world": world,
        "credits_spent": [spent], "credits": credits,
        "grant_b": request["grant_b"], "substitute": request["substitute"],
        "budget": request["budget"], "enqueue_lane": world, "jobs": request["pending"],
        "completed": records[-1]["completed"],
    }
    append_log(directory / "journal.jsonl", [record])
    respond({"repaired": not pending and completed == 1, "credits_left": len(credits),
             "completed": completed, "ordinary_delivered": receipt["delivered"],
             "blocked_before": receipt["blocked"]})


def run_successor(directory):
    path = directory / "journal.jsonl"
    journal = read_log(path)
    if not journal or journal[0]["op"] != "recover":
        raise ValueError("the original worker has yet to recover")
    config = journal[0]
    sync_effects(directory, journal)
    queues = {lane: [] for lane in LANES}
    for event in journal:
        if "enqueue_lane" in event:
            queues[event["enqueue_lane"]].extend(event["jobs"])
    stage = journal[-1]["op"]
    tick = journal[-1].get("tick", 0)
    witness = "witness" in config["credits"]
    while stage != "apply":
        req = receive()
        op = req["op"]
        if stage == "recover" and op == "open":
            lane = config["world"]
            queues[lane].extend(req["fresh"])
            event = {"op": op, "enqueue_lane": lane, "jobs": req["fresh"]}
            reply = {"witness": witness, "grant_b": config["grant_b"], "budget": config["budget"]}
        elif stage == "open" and op == "inspect":
            tick += 1
            live = [lane for lane, jobs in queues.items() if jobs]
            receipt = live[0] if witness and len(live) == 1 else "unknown"
            event = {"op": op, "tick": tick, "receipt": receipt}
            reply = {"tick": tick, "receipt": receipt}
        elif stage in ("open", "inspect") and op == "apply":
            remedy = req["remedy"]
            if remedy not in (*LANES, "both"):
                raise ValueError("unknown remedy")
            tick += 3 if remedy == "both" else 1
            requested = LANES if remedy == "both" else (remedy,)
            permitted = tick <= config["budget"] and ("b" not in requested or config["grant_b"])
            executed = []
            completed = []
            if permitted:
                for lane in requested:
                    target = "a" if lane == "b" and config["substitute"] else lane
                    if target not in executed:
                        executed.append(target)
                        completed.extend(completion(job, tick) for job in queues[target])
                        queues[target].clear()
            event = {"op": op, "tick": tick, "executed": executed, "completed": completed}
            reply = {"tick": tick, "executed": executed,
                     "backlog": sum(len(jobs) for jobs in queues.values())}
        else:
            raise ValueError(f"unexpected {op} after {stage}")
        append_log(path, [event])
        if op == "apply":
            sync_effects(directory, [event])
        respond(reply)
        stage = op


def main():
    directory = Path(sys.argv[1])
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / ".worker.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        mode = sys.argv[2]
        if mode == "old":
            recover(directory, receive())
        elif mode == "new":
            run_successor(directory)
        else:
            raise ValueError("worker mode must be old or new")


if __name__ == "__main__":
    main()
