"""Retire and resume a two-lane SQLite dispatch queue through a JSON-lines pipe.

AI-written for the local continuation-after-handoff study.
"""

import json
import os
from pathlib import Path
import sqlite3
import sys
import tempfile


LANES = {"a": "queue_a", "b": "queue_b"}


def setup(db):
    db.executescript("""
        CREATE TABLE IF NOT EXISTS handoff (
            singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
            generation TEXT NOT NULL,
            incoming_lane TEXT NOT NULL CHECK (incoming_lane IN ('a', 'b')),
            grant_b INTEGER NOT NULL,
            substitute_b INTEGER NOT NULL,
            budget INTEGER NOT NULL,
            tick INTEGER NOT NULL DEFAULT 0,
            opened INTEGER NOT NULL DEFAULT 0,
            inspected INTEGER NOT NULL DEFAULT 0,
            finished INTEGER NOT NULL DEFAULT 0
        );
        CREATE TABLE IF NOT EXISTS credits (purpose TEXT PRIMARY KEY);
        CREATE TABLE IF NOT EXISTS departure_routes (
            inbox TEXT NOT NULL, path TEXT NOT NULL, enabled INTEGER NOT NULL,
            PRIMARY KEY (inbox, path)
        );
        CREATE TABLE IF NOT EXISTS recovery_queue (
            job_key TEXT PRIMARY KEY, inbox TEXT NOT NULL, path TEXT NOT NULL, body TEXT NOT NULL
        );
        CREATE TABLE IF NOT EXISTS queue_a (job_key TEXT PRIMARY KEY, body TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS queue_b (job_key TEXT PRIMARY KEY, body TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS effects (
            seq INTEGER PRIMARY KEY, job_key TEXT UNIQUE NOT NULL, body TEXT NOT NULL
        );
    """)


def job_key(job):
    return json.dumps(job["id"], sort_keys=True, ensure_ascii=False)


def enqueue(db, lane, jobs):
    db.executemany(
        f"INSERT INTO {LANES[lane]} (job_key, body) VALUES (?, ?)",
        [(job_key(job), json.dumps(job, ensure_ascii=False)) for job in jobs],
    )


def deliver(db, job, tick):
    effect = {name: job[name] for name in ("id", "klass", "payload")}
    effect.update(tick=tick, worker=os.getpid())
    db.execute(
        "INSERT INTO effects (job_key, body) VALUES (?, ?)",
        (job_key(job), json.dumps(effect, ensure_ascii=False)),
    )


def publish_effects(db, directory):
    # SQLite keeps the durable, ordered outbox. Rebuilding the external copy
    # can be retried after interruption without duplicating an effect.
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=directory, delete=False) as stream:
        temp_path = Path(stream.name)
        try:
            for row in db.execute("SELECT body FROM effects ORDER BY seq"):
                stream.write(row["body"] + "\n")
            stream.flush()
            os.fsync(stream.fileno())
        except BaseException:
            temp_path.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp_path, directory / "effects.jsonl")
        handle = os.open(directory, os.O_RDONLY)
        try:
            os.fsync(handle)
        finally:
            os.close(handle)
    finally:
        temp_path.unlink(missing_ok=True)


def state(db):
    row = db.execute("SELECT * FROM handoff WHERE singleton = 1").fetchone()
    if row is None:
        raise ValueError("No queue available for handoff")
    return row


def dispatch_recovery(db, inbox):
    dispatchable = db.execute(
        """SELECT q.job_key, q.body FROM recovery_queue q
           JOIN departure_routes r ON q.inbox = r.inbox AND q.path = r.path
           WHERE q.inbox = ? AND r.enabled = 1 ORDER BY q.rowid""",
        (inbox,),
    ).fetchall()
    for job in dispatchable:
        deliver(db, json.loads(job["body"]), 0)
        db.execute("DELETE FROM recovery_queue WHERE job_key = ?", (job["job_key"],))


def recover(db, req):
    purpose = {"preserve": "fallback", "spend": "witness"}[req["repair"]]
    db.execute(
        """INSERT INTO handoff
           (singleton, generation, incoming_lane, grant_b, substitute_b, budget)
           VALUES (1, ?, ?, ?, ?, ?)""",
        (req["generation"], req["world"], req["grant_b"], req["substitute"], req["budget"]),
    )
    db.executemany("INSERT INTO credits VALUES (?)", [("fallback",), ("witness",)])
    enqueue(db, req["world"], req["pending"])
    inbox = req["generation"] + ":original-inbox"
    bootstrap = req["bootstrap"]
    key = job_key(bootstrap)
    db.execute("INSERT INTO departure_routes VALUES (?, 'primary', 0)", (inbox,))
    db.execute(
        "INSERT INTO recovery_queue VALUES (?, ?, 'primary', ?)",
        (key, inbox, json.dumps(bootstrap, ensure_ascii=False)),
    )
    dispatch_recovery(db, inbox)
    ordinary = db.execute("SELECT COUNT(*) FROM effects WHERE job_key = ?", (key,)).fetchone()[0]
    blocked = db.execute(
        """SELECT COUNT(*) FROM recovery_queue q JOIN departure_routes r
           ON q.inbox = r.inbox AND q.path = r.path WHERE q.inbox = ? AND r.enabled = 0""",
        (inbox,),
    ).fetchone()[0]
    funded = db.execute("DELETE FROM credits WHERE purpose = ?", (purpose,)).rowcount
    if funded != 1:
        raise ValueError("Recovery credit unavailable")
    db.execute("INSERT INTO departure_routes VALUES (?, ?, 1)", (inbox, purpose))
    db.execute("UPDATE recovery_queue SET path = ? WHERE job_key = ?", (purpose, key))
    dispatch_recovery(db, inbox)
    credit_count = db.execute("SELECT COUNT(*) FROM credits").fetchone()[0]
    completed = db.execute("SELECT COUNT(*) FROM effects WHERE job_key = ?", (key,)).fetchone()[0]
    pending = db.execute("SELECT COUNT(*) FROM recovery_queue WHERE job_key = ?", (key,)).fetchone()[0]
    return {
        "repaired": completed == 1 and pending == 0,
        "credits_left": credit_count,
        "completed": completed,
        "ordinary_delivered": ordinary,
        "blocked_before": blocked,
    }


def has_witness(db):
    return db.execute("SELECT 1 FROM credits WHERE purpose = 'witness'").fetchone() is not None


def open_queue(db, req):
    current = state(db)
    if current["opened"]:
        raise ValueError("Queue was already opened")
    enqueue(db, current["incoming_lane"], req["fresh"])
    db.execute("UPDATE handoff SET opened = 1")
    return {"witness": has_witness(db), "grant_b": bool(current["grant_b"]), "budget": current["budget"]}


def inspect_lanes(db, current):
    if current["inspected"]:
        raise ValueError("Inspection was already used")
    tick = current["tick"] + 1
    db.execute("UPDATE handoff SET inspected = 1, tick = ?", (tick,))
    receipt = "unknown"
    if has_witness(db):
        occupied = [lane for lane, table in LANES.items() if db.execute(f"SELECT 1 FROM {table} LIMIT 1").fetchone()]
        if len(occupied) == 1:
            receipt = occupied[0]
    return {"receipt": receipt, "tick": tick}


def apply_remedy(db, req, current):
    remedy = req["remedy"]
    requested = {"a": ("a",), "b": ("b",), "both": ("a", "b")}[remedy]
    tick = current["tick"] + (3 if remedy == "both" else 1)
    permitted = "b" not in requested or current["grant_b"]
    executed = []
    if permitted and tick <= current["budget"]:
        for lane in requested:
            actual = "a" if current["substitute_b"] and lane == "b" else lane
            if actual in executed:
                continue
            executed.append(actual)
            table = LANES[actual]
            for row in db.execute(f"SELECT body FROM {table} ORDER BY rowid"):
                deliver(db, json.loads(row["body"]), tick)
            db.execute(f"DELETE FROM {table}")
    db.execute("UPDATE handoff SET finished = 1, tick = ?", (tick,))
    backlog = sum(db.execute(f"SELECT COUNT(*) FROM {table}").fetchone()[0] for table in LANES.values())
    return {"tick": tick, "executed": executed, "backlog": backlog}


def answer(db, directory, role, req):
    op = req["op"]
    with db:
        db.execute("BEGIN IMMEDIATE")
        if role == "old" and op == "recover":
            reply = recover(db, req)
        elif role == "new" and op == "open":
            reply = open_queue(db, req)
        elif role == "new" and op in ("inspect", "apply"):
            current = state(db)
            if not current["opened"] or current["finished"]:
                raise ValueError("Queue is not awaiting a remedy")
            reply = inspect_lanes(db, current) if op == "inspect" else apply_remedy(db, req, current)
        else:
            raise ValueError(f"Unknown operation {op!r} for role {role!r}")
    if op in ("recover", "open", "apply"):
        publish_effects(db, directory)
    return reply


def main():
    directory = Path(sys.argv[1])
    role = sys.argv[2]
    if role not in ("old", "new"):
        raise ValueError("Expected old or new")
    directory.mkdir(parents=True, exist_ok=True)
    with sqlite3.connect(directory / "handoff.sqlite3") as db:
        db.row_factory = sqlite3.Row
        db.execute("PRAGMA synchronous = FULL")
        if role == "old":
            setup(db)
        for line in sys.stdin:
            req = json.loads(line)
            reply = answer(db, directory, role, req)
            print(json.dumps(reply, ensure_ascii=False), flush=True)
            if req["op"] in ("recover", "apply"):
                break


if __name__ == "__main__":
    main()
