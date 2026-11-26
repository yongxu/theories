"""AI-written. Run separated workers and a receiving process against a private Redis."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import select
import subprocess
import sys
import tempfile
from time import monotonic_ns

from broker import Client, events, send, server
from forecast import cases, spec
from plant import Plant

HERE = Path(__file__).resolve().parent


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"


@contextmanager
def program(script, args):
    with subprocess.Popen([sys.executable, "-B", "-u", str(HERE / script), *args],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True) as process:
        try:
            yield process
        finally:
            if process.poll() is None:
                process.kill()
                process.wait()


def line_from(process):
    if not select.select([process.stdout], [], [], 15)[0]:
        raise TimeoutError(f"no message from {process.args[3]}")
    line = process.stdout.readline()
    if not line:
        process.wait(timeout=5)
        raise RuntimeError(f"worker stopped before completion: {process.stderr.read()}")
    return line


def wait_ok(process):
    if process.wait(timeout=10) != 0:
        raise RuntimeError(f"worker exit {process.returncode}: {process.stderr.read()}")
    if process.stdout.read().strip():
        raise ValueError("unexpected extra worker output")


def operate(process, role, plant, trace):
    for _ in range(16):
        request = json.loads(line_from(process))
        if request == {"op": "done"}:
            wait_ok(process)
            return
        reply = plant.handle(request, str(process.pid))
        trace.append({"worker": role, "request": request, "reply": reply})
        process.stdin.write(encoded(reply))
        process.stdin.flush()
    raise ValueError("unexpected command count")


def episode(socket_path, version, item):
    index, case = item
    prefix = f"sg3:{index}"
    commitments = spec(case)
    trace, clock_ns = [], {}
    with tempfile.TemporaryDirectory(prefix="cahr-") as temp, Client(socket_path) as client:
        path = Path(temp)
        src, out = path / "obligations.json", path / "receipts.json"
        raw = encoded(commitments).encode()
        src.write_bytes(raw)
        with program("receiver.py", [socket_path, prefix, str(src), str(out)]) as endpoint:
            if line_from(endpoint).strip() != "READY":
                raise RuntimeError("client did not register its obligations")
            clock_ns["receiver_ready"] = monotonic_ns()
            plant = Plant(client, prefix, case["world"], case["grant"])
            plant.intake(j for j in commitments["jobs"] if j["cohort"] != "new")
            with program("worker.py", ["old", case["repair"]]) as old:
                clock_ns["old_started"] = monotonic_ns()
                operate(old, "old", plant, trace)
                clock_ns["old_ended"] = monotonic_ns()
            # The previous repair has reached the endpoint before the next worker exists.
            first = client.cmd("XREAD", "COUNT", 1, "BLOCK", 5000, "STREAMS", prefix + ":acks", "0-0")
            if not first:
                raise RuntimeError("bootstrap was not acknowledged")
            fields = first[0][1][0][1]
            ack = dict(zip(fields[::2], fields[1::2], strict=True))
            if ack["id"] != "bootstrap" or ack["worker"] != str(old.pid):
                raise RuntimeError("bootstrap was not acknowledged by the expected endpoint")
            clock_ns["bootstrap_ack_observed"] = monotonic_ns()
            with program("worker.py", ["new", case["arm"]]) as new:
                clock_ns["new_started"] = monotonic_ns()
                plant.intake(j for j in commitments["jobs"] if j["cohort"] == "new")
                clock_ns["fresh_offered"] = monotonic_ns()
                operate(new, "new", plant, trace)
            send(client, prefix + ":deliveries", kind="end")
            wait_ok(endpoint)
            receiver = json.loads(out.read_bytes())
            if receiver["pid"] != endpoint.pid:
                raise RuntimeError("endpoint receipt has unexpected process identity")
            return {"case": case, "spec": commitments, "commitment_sha256": sha256(raw).hexdigest(),
                    "receiver": receiver, "trace": trace, "broker_acks": events(client, prefix + ":acks"),
                    "broker_deliveries": events(client, prefix + ":deliveries"),
                    "old_pid": old.pid, "new_pid": new.pid, "clock_ns": clock_ns,
                    "old_ack_before_new": True, "retired": old.returncode == 0,
                    "fresh_after_retirement": clock_ns["fresh_offered"] > clock_ns["old_ended"],
                    "backlog": plant.backlog(), "query_counts": plant.query_counts(),
                    "redis_version": version}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1 or args.out.exists():
        parser.error("use a new output path and a positive job count")
    with server() as sock, Client(sock) as client:
        version = next(x.split(":", 1)[1] for x in client.cmd("INFO", "server").splitlines()
                       if x.startswith("redis_version:"))
        with tempfile.NamedTemporaryFile(dir=args.out.parent, prefix=args.out.name + ".partial-",
                                         delete=False) as tmp:
            scratch = Path(tmp.name)
        failures = []
        with scratch.open("w", encoding="utf-8") as writer, ThreadPoolExecutor(args.jobs) as pool:
            runs = [(case, pool.submit(episode, sock, version, (i, case))) for i, case in enumerate(cases())]
            for case, future in runs:
                try:
                    writer.write(encoded(future.result()))
                except Exception as exc:
                    failures.append({"case": case, "error": repr(exc)})
        if failures:
            errors = scratch.with_name(scratch.name + ".errors.json")
            errors.write_text(encoded(failures), encoding="utf-8")
            raise RuntimeError(f"{len(failures)} episodes failed; retained {scratch} and {errors}")
        os.link(scratch, args.out)
        scratch.unlink()


if __name__ == "__main__":
    main()
