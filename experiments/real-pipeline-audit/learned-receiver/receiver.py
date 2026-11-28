"""AI-written. Separate local receiver owns delivery records and the receipt stream."""
import json
import sqlite3
import sys
from time import monotonic_ns


def receiver(db):
    if db.execute("PRAGMA journal_mode=WAL").fetchone()[0] != "wal":
        raise RuntimeError("receiver needs WAL")
    db.executescript("""
        CREATE TABLE delivery (trial INTEGER, stage TEXT, client INTEGER,
                               PRIMARY KEY(trial,stage,client));
        CREATE TABLE read_log (trial INTEGER PRIMARY KEY, payload_bits INTEGER);
        CREATE TABLE ack (trial INTEGER, client INTEGER, PRIMARY KEY(trial,client));
    """)
    for raw in sys.stdin:
        op, trial, values = json.loads(raw)
        if op == "prefix":
            envelopes, route_open, publish = values
            for i, payload in envelopes:
                if payload != f"{trial}/prefix/{i}" or i not in (0, 1):
                    raise ValueError("invalid sender envelope")
            received = [i for i, _ in envelopes if route_open[i]]
            with db:
                db.executemany("INSERT INTO delivery VALUES (?, 'prefix', ?)",
                               [(trial, i) for i in received])
                db.executemany("INSERT INTO ack VALUES (?,?)",
                               [(trial, i) for i in received if publish[i]])
            result = None
        elif op == "read":
            cursor = db.execute("SELECT client FROM ack WHERE trial=? ORDER BY client", (trial,))
            known = {row[0] for row in cursor}
            result = [int(i in known) for i in range(2)]
            with db:
                db.execute("INSERT INTO read_log VALUES (?, ?)", (trial, len(result)))
        elif op == "close":
            with db:
                for i, payload in values:
                    if i not in (0, 1) or payload != f"{trial}/final/{i}":
                        raise ValueError("invalid final envelope")
                    db.execute("INSERT INTO delivery VALUES (?, 'final', ?)", (trial, i))
                db.execute("INSERT OR IGNORE INTO ack SELECT trial,client FROM delivery WHERE trial=?", (trial,))
            result = None
        else:
            raise ValueError(op)
        print(json.dumps([result, monotonic_ns()]), flush=True)


if __name__ == "__main__":
    with sqlite3.connect(sys.argv[1]) as connection:
        receiver(connection)
