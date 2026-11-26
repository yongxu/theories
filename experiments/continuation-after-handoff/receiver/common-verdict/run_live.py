"""AI-written. Collect the frozen eight histories and endpoint commitments on private Redis."""

import argparse
from contextlib import contextmanager
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
from secrets import token_hex
import subprocess
import sys
import tempfile
from time import monotonic, monotonic_ns, sleep

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from broker import Client, events, send, server
from forecast import spec
from plant import Plant
from run import encoded, line_from, operate, program, wait_ok


def cases():
    for repair, delay, withhold in product(("preserve", "spend"), (0, 1), (False, True)):
        yield {"world": "swapped", "grant": True, "reporting": True, "urgent": True,
               "arm": "local", "repair": repair, "ack_delay": delay, "withhold": withhold}


def stream_entries(client, stream):
    entries = []
    for stream_id, flat in client.cmd("XRANGE", stream, "-", "+"):
        fields = dict(zip(flat[::2], flat[1::2], strict=True))
        if 2 * len(fields) != len(flat):
            raise ValueError(f"duplicate field in stream {stream}")
        entries.append({"stream_id": stream_id, "fields": fields})
    return entries


def target_records(rows, kind, target):
    return [{"id": row["id"], "payload": row["payload"], "tick": int(row["tick"])}
            for row in rows if row["kind"] == kind
            and (row["id"], row["payload"]) == (target["id"], target["payload"])]


def wait_for_commit(client, prefix, endpoint):
    # Wait for existence without reading the receiving judge's answer.
    deadline = monotonic() + 15
    while monotonic() < deadline:
        if client.cmd("XLEN", prefix + ":receiver-report") == 1:
            return
        if endpoint.poll() is not None:
            raise RuntimeError("receiver exited before verdict: " + endpoint.stderr.read())
        sleep(0.005)
    raise TimeoutError("receiving judge did not commit at the close")


@contextmanager
def judge(mode, directory):
    command = [sys.executable, "-I", "-S", str(HERE / "readers.py"), mode]
    with subprocess.Popen(command, cwd=directory, env={}, text=True, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
        try:
            yield child
        finally:
            if child.poll() is None:
                child.kill()
                child.wait()


def write_packet(child, packet):
    child.stdin.write(encoded(packet))
    child.stdin.flush()


def observe_workers(client, prefix, row, directory, target):
    """Route only the declared cut fields to each judge, saving the packet actually sent."""
    cut_stream = [entry["fields"] for entry in stream_entries(client, prefix + ":acks")]
    if not cut_stream or cut_stream[-1] != {"kind": "close", "tick": str(target["due"])}:
        raise ValueError("endpoint has not closed the registered target window")
    close = int(cut_stream[-1]["tick"])
    cut_acks = target_records(cut_stream[:-1], "ack", target)
    dispatched = target_records(events(client, prefix + ":deliveries"), "delivery", target)
    worker_trace = [{"request": item["request"], "reply": item["reply"]}
                    for item in row["trace"] if item["worker"] == "new"]
    signals = [item["reply"]["signal"] for item in worker_trace
               if item["request"]["op"] == "challenge"]
    if len(signals) != 1:
        raise ValueError("successor did not receive exactly one local challenge reply")
    base = {"target": target, "close": close, "strategy": row["case"]["arm"], "trace": worker_trace}
    views = {"baseline": base, "duplicate": {**base, "copied_flag": signals[0]},
             "ack": {**base, "acks": cut_acks},
             "dispatch": {**base, "dispatches": dispatched, "delay": row["spec"]["ack_delay"]},
             "late": base}
    for mode, view in views.items():
        with judge(mode, directory) as child:
            report = {"input": view, "pid": child.pid}
            row["worker_reports"][mode] = report
            write_packet(child, view)
            if mode != "late":
                child.stdin.close()
            result = json.loads(line_from(child))
            if not isinstance(result, dict) or result.keys() != {"verdict"} or type(result["verdict"]) is not bool:
                raise ValueError(f"invalid {mode} commitment: {result!r}")
            report["verdict"] = result["verdict"]
            report["stream_id"] = send(client, prefix + ":worker-reports", kind="verdict", arm=mode,
                                       input=encoded(view).strip(), pid=child.pid,
                                       answer="yes" if result["verdict"] else "no")
            report["committed_ns"] = monotonic_ns()
            if mode == "late":
                # This child has only its baseline packet until its first line was
                # received and committed to Redis. Its second line witnesses delivery.
                packet = {"acks": cut_acks, "close": close}
                delivery = {"input": packet, "sent_ns": monotonic_ns()}
                row["late_delivery"] = delivery
                write_packet(child, packet)
                child.stdin.close()
                delivery["reply"] = json.loads(line_from(child))
                delivery["acknowledged_ns"] = monotonic_ns()
                if delivery["reply"] != {"received_after_commit": True, "record_count": len(cut_acks)}:
                    raise ValueError(f"invalid post-commit receipt: {delivery['reply']!r}")
            wait_ok(child)


def collect(client, socket_path, row, path):
    case, prefix, clock = row["case"], row["namespace"], row["clock_ns"]
    raw_spec = encoded(row["spec"]).encode("utf-8")
    row["commitment_sha256"] = sha256(raw_spec).hexdigest()
    source, output = path / "commitments.json", path / "receiver.json"
    source.write_bytes(raw_spec)
    judge_dir = path / "worker-side"
    judge_dir.mkdir()
    target_job, = (job for job in row["spec"]["jobs"] if job["id"] == "old-quiet")
    target = {key: target_job[key] for key in ("id", "payload", "due")}
    args = [socket_path, prefix, str(source), str(output)]
    if case["withhold"]:
        args.append("--withhold-target")
    try:
        with program("common-verdict/endpoint.py", args) as endpoint:
            row["endpoint_pid"] = endpoint.pid
            if line_from(endpoint).strip() != "READY":
                raise RuntimeError("receiver did not register its commitments")
            clock["receiver_ready"] = monotonic_ns()
            plant = Plant(client, prefix, case["world"], case["grant"])
            plant.intake(job for job in row["spec"]["jobs"] if job["cohort"] != "new")
            with program("worker.py", ["old", case["repair"]]) as old:
                row["old_pid"] = old.pid
                clock["old_started"] = monotonic_ns()
                operate(old, "old", plant, row["trace"])
                clock["old_ended"] = monotonic_ns()
                row["retired"] = old.returncode == 0
            first = client.cmd("XREAD", "COUNT", 1, "BLOCK", 5000, "STREAMS", prefix + ":acks", "0-0")
            if not first:
                raise TimeoutError("bootstrap was not acknowledged")
            flat = first[0][1][0][1]
            ack = dict(zip(flat[::2], flat[1::2], strict=True))
            if (ack.get("kind"), ack.get("id"), ack.get("worker")) != ("ack", "bootstrap", str(old.pid)):
                raise RuntimeError("unexpected acknowledgement before successor start")
            clock["bootstrap_ack_observed"] = monotonic_ns()
            row["old_ack_before_new"] = True
            with program("worker.py", ["new", case["arm"]]) as new:
                row["new_pid"] = new.pid
                clock["new_started"] = monotonic_ns()
                plant.intake(job for job in row["spec"]["jobs"] if job["cohort"] == "new")
                clock["fresh_offered"] = monotonic_ns()
                row["fresh_after_retirement"] = clock["fresh_offered"] > clock["old_ended"]
                operate(new, "new", plant, row["trace"])
                clock["new_ended"] = monotonic_ns()
            clock["cut_requested"] = monotonic_ns()
            send(client, prefix + ":deliveries", kind="close", tick=target["due"])
            wait_for_commit(client, prefix, endpoint)
            clock["receiver_verdict_observed"] = monotonic_ns()
            observe_workers(client, prefix, row, judge_dir, target)
            clock["flush_requested"] = monotonic_ns()
            send(client, prefix + ":deliveries", kind="flush", tick=target["due"] + 1)
            send(client, prefix + ":deliveries", kind="end")
            wait_ok(endpoint)
            clock["receiver_ended"] = monotonic_ns()
            row.update(backlog=plant.backlog(), query_counts=plant.query_counts())
    finally:
        # Keep available evidence even if the endpoint exits or a judge fails.
        # Capture these independently so one transport/parser error cannot erase others.
        for key, fetch in (
            ("broker_ack_entries", lambda: stream_entries(client, prefix + ":acks")),
            ("broker_delivery_entries", lambda: stream_entries(client, prefix + ":deliveries")),
            ("broker_receiver_reports", lambda: events(client, prefix + ":receiver-report")),
            ("broker_worker_reports", lambda: events(client, prefix + ":worker-reports")),
            ("broker_signals", lambda: events(client, prefix + ":signals")),
        ):
            try:
                row[key] = fetch()
            except Exception as error:
                row.setdefault("capture_errors", {})[key] = repr(error)
        if "broker_ack_entries" in row:
            row["broker_acks"] = [entry["fields"] for entry in row["broker_ack_entries"]]
        if "broker_delivery_entries" in row:
            row["broker_deliveries"] = [entry["fields"] for entry in row["broker_delivery_entries"]]
        if output.is_file():
            try:
                row["receiver"] = json.loads(output.read_text("utf-8"))
            except (ValueError, OSError) as error:
                row.setdefault("capture_errors", {})["receiver"] = repr(error)
    if row.get("capture_errors") or row.get("receiver", {}).get("pid") != row["endpoint_pid"]:
        raise ValueError("incomplete receiver or stream evidence")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="unused raw JSONL output path")
    parser.add_argument("--engineering-case", type=int, choices=range(8), metavar="0..7",
                        help="collect one explicitly labelled engineering trial")
    args = parser.parse_args()
    rows = list(cases())
    if args.engineering_case is not None:
        rows = [rows[args.engineering_case]]
    kind = "frozen-grid" if args.engineering_case is None else "engineering"
    failures = 0
    # Exclusive create protects earlier runs. Flush each history, including partial
    # evidence from a failed one, before starting another; a crashed run stays visible.
    with args.out.open("x", encoding="utf-8") as output:
        try:
            with server() as socket_path, Client(socket_path) as client:
                version = next(line.split(":", 1)[1] for line in client.cmd("INFO", "server").splitlines()
                               if line.startswith("redis_version:"))
                for case in rows:
                    row = {"run_kind": kind, "namespace": "cv:" + token_hex(16),
                           "redis_version": version, "case": case, "spec": spec(case),
                           "trace": [], "clock_ns": {}, "worker_reports": {}}
                    try:
                        with tempfile.TemporaryDirectory(prefix="cv-") as tmp:
                            collect(client, socket_path, row, Path(tmp))
                        row["status"] = "ok"
                    except Exception as error:
                        row.update(status="error", error=repr(error))
                        failures += 1
                    output.write(encoded(row))
                    output.flush()
                    os.fsync(output.fileno())
        except Exception as error:
            output.write(encoded({"run_kind": kind, "status": "error", "stage": "run", "error": repr(error)}))
            raise
    if failures:
        raise SystemExit(f"{failures} histories failed; evidence retained in {args.out}")


if __name__ == "__main__":
    main()
