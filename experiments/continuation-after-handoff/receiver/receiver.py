"""AI-written. Independent client endpoint for the receiver-confirmed handoff study."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import tempfile
import time

from broker import Client


def read_commitment(spec_path):
    raw = spec_path.read_bytes()
    spec = json.loads(raw)
    jobs = spec["jobs"]
    if not isinstance(jobs, list) or not jobs:
        raise ValueError("expected a nonempty list of client obligations")
    ids = set()
    bootstrap_ids = []
    for job in jobs:
        job_id = job["id"]
        if not isinstance(job_id, str) or not job_id or job_id in ids:
            raise ValueError("each client obligation needs a distinct nonempty ID")
        ids.add(job_id)
        if job["cohort"] not in ("bootstrap", "old", "new"):
            raise ValueError("unknown client cohort")
        if type(job["due"]) is not int or job["due"] < 0 or type(job["reporter"]) is not bool:
            raise ValueError("invalid client due tick or reporting role")
        if not isinstance(job["payload"], str):
            raise ValueError("client payload must be text")
        if job["cohort"] == "bootstrap":
            bootstrap_ids.append(job_id)
    if len(bootstrap_ids) != 1:
        raise ValueError("expected exactly one bootstrap obligation")
    if type(spec["ack_delay"]) is not int or spec["ack_delay"] < 0:
        raise ValueError("acknowledgement delay must be a nonnegative integer")
    if type(spec["probe_truth"]) is not int or spec["probe_truth"] not in (0, 1):
        raise ValueError("expected binary receiver-side probe truth")
    if type(spec["reporting"]) is not bool:
        raise ValueError("expected a receiver reporting flag")
    return hashlib.sha256(raw).hexdigest(), bootstrap_ids[0], spec


def receive(client, prefix, bootstrap_id, spec):
    stream = prefix + ":deliveries"
    cursor = "0-0"  # Also receive messages retained before the first XREAD.
    receipts = []
    probes = []
    stop_at = time.monotonic() + 60
    while time.monotonic() < stop_at:
        reply = client.cmd("XREAD", "BLOCK", 500, "STREAMS", stream, cursor)
        if reply is None:
            continue
        [(name, entries)] = reply
        if name != stream:
            raise ValueError("unexpected delivery stream")
        for index, (cursor, flat) in enumerate(entries):
            if len(flat) % 2 or len(set(flat[::2])) != len(flat) // 2:
                raise ValueError("invalid Redis stream fields")
            fields = dict(zip(flat[::2], flat[1::2]))
            if fields["kind"] == "end":
                if index != len(entries) - 1:
                    raise ValueError("queued delivery after end marker")
                return receipts, probes
            if fields["kind"] == "probe":
                if fields["bit"] not in ("0", "1") or fields["id"] != "old-report" or fields["tick"] != "1":
                    raise ValueError("invalid recipient probe")
                bit = int(fields["bit"])
                mismatch = bit != spec["probe_truth"]
                reported = mismatch and spec["reporting"]
                client.cmd("XADD", prefix + ":signals", "*", "kind", "signal" if reported else "quiet")
                probes.append({"id": fields["id"], "bit": bit, "tick": 1,
                               "mismatch": mismatch, "reported": reported})
                continue
            if fields["kind"] != "delivery":
                raise ValueError("unknown delivery record")
            job_id, payload, worker = fields["id"], fields["payload"], fields["worker"]
            dispatch_tick = int(fields["tick"])
            if dispatch_tick < 0 or str(dispatch_tick) != fields["tick"]:
                raise ValueError("invalid dispatch tick")
            ack_tick = dispatch_tick if job_id == bootstrap_id else dispatch_tick + spec["ack_delay"]
            client.cmd("XADD", prefix + ":acks", "*", "id", job_id, "payload", payload,
                       "worker", worker, "tick", ack_tick)
            receipts.append({"id": job_id, "payload": payload, "worker": worker,
                             "dispatch_tick": dispatch_tick, "ack_tick": ack_tick,
                             "stream_id": cursor})
    raise TimeoutError("no end marker within 60 seconds of receiver readiness")


def publish(path, result):
    handle = tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=path.parent, delete=False)
    temporary = Path(handle.name)
    try:
        with handle:
            handle.write(json.dumps(result, sort_keys=True) + "\n")
        os.link(temporary, path)  # A complete artifact, only if the name is still free.
    finally:
        temporary.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("socket")
    parser.add_argument("prefix")
    parser.add_argument("spec", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    if args.out.exists():
        raise FileExistsError(args.out)
    commitment, bootstrap_id, spec = read_commitment(args.spec)
    with Client(args.socket) as client:
        print("READY", flush=True)
        receipts, probes = receive(client, args.prefix, bootstrap_id, spec)
    publish(args.out, {"pid": os.getpid(), "commitment_sha256": commitment,
                       "receipts": receipts, "ack_count": len(receipts), "probes": probes})


if __name__ == "__main__":
    main()
