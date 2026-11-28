"""AI-written. Run a local SQLite handoff, then score durable deliveries."""
import argparse
from collections import defaultdict
from contextlib import contextmanager
import gzip
from hashlib import sha256
import json
from pathlib import Path
import random
import sqlite3
import subprocess
import sys
import tempfile
from time import monotonic_ns

from policies import choose, learned

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
COHORTS = ("timely", "partial", "withheld")
ARMS = ("learned", "keyed", "shuffled", "after_commit", "threshold", "deficit")
CANDIDATES = (1, 2, 3, 4)


def cases(mode):
    for block, cohort in enumerate(COHORTS):
        start, n = (410, 16) if mode == "pilot" else (91000, 96)
        for i in range(n):
            yield cohort, start + block * 1000 + i


def workload(cohort, seed):
    rng = random.Random(f"learned-receiver-v1-{seed}")
    submit = [int(rng.random() < 0.65) for _ in range(2)]
    route_open = [rng.random() < 0.7 for _ in range(2)]
    available = [int(rng.random() < {"timely": 1, "partial": 0.5, "withheld": 0}[cohort])
                 for _ in range(2)]
    return submit, route_open, available, rng.randrange(2)


def verify_freeze():
    manifest_path = HERE / "FREEZE.json"
    relative = manifest_path.relative_to(ROOT).as_posix()
    commit = subprocess.check_output(["git", "log", "-1", "--format=%H", "--", relative],
                                     cwd=ROOT, text=True).strip()
    if not commit:
        raise ValueError("commit the freeze before opening the evaluation")
    def committed(path):
        return subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=ROOT)
    if committed(relative) != manifest_path.read_bytes():
        raise ValueError("uncommitted freeze")
    for path, expected in json.loads(manifest_path.read_text())["sha256"].items():
        for data in ((ROOT / path).read_bytes(), committed(path)):
            if sha256(data).hexdigest() != expected:
                raise ValueError(f"freeze mismatch: {path}")
    return commit


@contextmanager
def endpoint(path):
    with subprocess.Popen([sys.executable, "-I", "-B", str(HERE / "receiver.py"), str(path)],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as child:
        def call(op, trial, value=None):
            child.stdin.write(json.dumps([op, trial, value]) + "\n")
            child.stdin.flush()
            response = json.loads(child.stdout.readline())
            return response
        try:
            yield call
        finally:
            child.stdin.close()
            if child.wait() != 0:
                raise RuntimeError("receiver exited with an error")


def dispatch(db, call, snapshot, trial, arm, submit, threshold, swap):
    proposal = learned(snapshot["weights"], submit)
    if proposal != snapshot["actions"]["".join(map(str, submit))]:
        raise ValueError("inference differs from the historical action")
    events = {"proposal": monotonic_ns()}
    masked = arm in ("learned", "after_commit")
    seen = [0, 0]
    if arm != "after_commit":
        packet, events["packet_read"] = call("read", trial)
        if not masked:
            seen = packet[::-1] if arm == "shuffled" and swap else packet
    action = choose(arm, proposal, submit, seen, threshold)
    events["choice"] = monotonic_ns()
    # Inserting the only slot closes its admission. Re-read it for actual dispatch.
    with db:
        db.execute("INSERT INTO final_slot VALUES (?, ?)", (trial, action))
    events["slot_commit"] = monotonic_ns()
    if arm == "after_commit":
        packet, events["packet_read"] = call("read", trial)
    selected = db.execute("SELECT action FROM final_slot WHERE trial=?", (trial,)).fetchone()[0]
    envelope = [] if selected == 2 else [[selected, f"{trial}/final/{selected}"]]
    _, events["receiver_close"] = call("close", trial, envelope)
    return {"arm": arm, "proposal": proposal, "action": selected, "packet": packet,
            "seen": seen, "threshold": threshold, "clock_ns": events}


def run(mode, threshold):
    snapshot = json.loads((HERE / "snapshot.json").read_text())
    rows = []
    with tempfile.TemporaryDirectory(prefix="two-client-") as tmp:
        endpoint_path = Path(tmp) / "receiver.sqlite"
        with sqlite3.connect(Path(tmp) / "sender.sqlite") as db, endpoint(endpoint_path) as call:
            if db.execute("PRAGMA journal_mode=WAL").fetchone()[0] != "wal":
                raise RuntimeError("sender needs WAL")
            db.executescript("""
                CREATE TABLE submitted (trial INTEGER, client INTEGER, payload TEXT, PRIMARY KEY(trial, client));
                CREATE TABLE final_slot (trial INTEGER PRIMARY KEY, action INTEGER NOT NULL);
                CREATE TRIGGER no_edit BEFORE UPDATE ON final_slot BEGIN SELECT RAISE(ABORT,'closed'); END;
                CREATE TRIGGER no_delete BEFORE DELETE ON final_slot BEGIN SELECT RAISE(ABORT,'closed'); END;
            """)
            for cohort, seed in cases(mode):
                requested, route_open, available, swap = workload(cohort, seed)
                variants = ([("threshold", t) for t in CANDIDATES] if mode == "pilot"
                            else [(a, threshold) for a in ARMS])
                for arm, t in variants:
                    trial = len(rows)
                    with db:
                        db.executemany("INSERT INTO submitted VALUES (?,?,?)",
                                       [(trial, i, f"{trial}/prefix/{i}") for i in range(2) if requested[i]])
                    envelopes = db.execute("SELECT client,payload FROM submitted WHERE trial=? ORDER BY client",
                                           (trial,)).fetchall()
                    submitted_ids = {i for i, _ in envelopes}
                    submit = [int(i in submitted_ids) for i in range(2)]
                    _, prefix = call("prefix", trial, [envelopes, route_open, available])
                    row = dispatch(db, call, snapshot, trial, arm, submit, t, swap)
                    row["clock_ns"]["prefix_commit"] = prefix
                    rows.append(dict(row, trial=trial, cohort=cohort, seed=seed, submitted=submit, swap=swap))
        # The adjudicator reads the recipient's *delivery* database only after the whole run.
        with sqlite3.connect(f"file:{endpoint_path}?mode=ro", uri=True) as evidence:
            for row in rows:
                records = evidence.execute("SELECT stage,client FROM delivery WHERE trial=? ORDER BY stage,client",
                                           (row["trial"],)).fetchall()
                row["deliveries"] = records
                row["receipt_query_bits"] = [v for v, in evidence.execute(
                    "SELECT payload_bits FROM read_log WHERE trial=?", (row["trial"],))]
    return rows


def metrics(row):
    before = {i for stage, i in row["deliveries"] if stage == "prefix"}
    final = {i for stage, i in row["deliveries"] if stage == "final"}
    p = row["proposal"]
    changed = p != row["action"]
    return {"served": len(before | final), "missed": 2 - len(before | final),
            "useful_final": len(final - before), "final_sends": len(final),
            "changed": int(changed), "false_veto": int(changed and p < 2 and p not in before)}


def calibrate(rows):
    totals = defaultdict(lambda: defaultdict(int))
    for row in rows:
        for key, value in metrics(row).items():
            totals[row["threshold"]][key] += value
    score = lambda t: (totals[t]["served"], -totals[t]["false_veto"], -totals[t]["changed"], t)
    return {"selected": max(CANDIDATES, key=score), "totals": totals, "cases": len(rows) // len(CANDIDATES)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("pilot", "heldout"))
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    if args.out.exists():
        raise FileExistsError(args.out)
    if args.mode == "pilot":
        result = calibrate(run("pilot", None))
        args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        return
    commit = verify_freeze()
    threshold = json.loads((HERE / "calibration.json").read_text())["selected"]
    rows = run("heldout", threshold)
    with gzip.open(args.out, "xt", encoding="utf-8") as f:
        for row in rows:
            f.write(json.dumps(dict(row, freeze_commit=commit), separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
