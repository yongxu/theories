"""AI-written. Receive SG3 dispatches and close an actual ordered acknowledgement window."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from broker import Client, send
from receiver import publish, read_commitment


def incoming(client, stream):
    cursor = "0-0"
    deadline = time.monotonic() + 60
    while time.monotonic() < deadline:
        batch = client.cmd("XREAD", "BLOCK", 500, "STREAMS", stream, cursor)
        if batch is None:
            continue
        [(name, entries)] = batch
        if name != stream:
            raise ValueError("unexpected delivery stream")
        for index, (cursor, flat) in enumerate(entries):
            fields = dict(zip(flat[::2], flat[1::2], strict=True))
            if len(fields) * 2 != len(flat):
                raise ValueError("duplicate delivery stream fields")
            if fields.get("kind") == "end" and index + 1 != len(entries):
                raise ValueError("delivery stream continued after end")
            yield cursor, fields
    raise TimeoutError("no end marker within the receiver time limit")


def acknowledge(client, stream, delivery, tick):
    ack_id = send(client, stream, kind="ack", id=delivery["id"], payload=delivery["payload"],
                  worker=delivery["worker"], tick=tick)
    return {**delivery, "ack_tick": tick, "ack_stream_id": ack_id}


def release(client, stream, pending, receipts, through):
    waiting = []
    for delivery, eligible in pending:
        if eligible <= through:
            receipts.append(acknowledge(client, stream, delivery, eligible))
        else:
            waiting.append((delivery, eligible))
    return waiting


def commit_report(client, prefix, target, receipts):
    matching = [{"id": r["id"], "payload": r["payload"], "tick": r["ack_tick"]}
                for r in receipts if r["id"] == target["id"] and r["payload"] == target["payload"]]
    reading = {"target": target, "close": 2, "acks": matching}
    encoded = json.dumps(reading, sort_keys=True, separators=(",", ":"))
    with subprocess.Popen([sys.executable, "-I", "-S", str(HERE / "readers.py"), "receiver"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True) as judge:
        try:
            output, error = judge.communicate(encoded + "\n", timeout=10)
        except subprocess.TimeoutExpired:
            judge.kill()
            judge.communicate()
            raise
        if judge.returncode or len(output.splitlines()) != 1:
            raise RuntimeError(f"receiver judge did not return one report: {error}")
        decision = json.loads(output)
        if not isinstance(decision, dict) or set(decision) != {"verdict"} or type(decision["verdict"]) is not bool:
            raise ValueError("receiver judge returned an invalid verdict")
        answer = decision["verdict"]
        send(client, prefix + ":receiver-report", kind="verdict", input=encoded,
             answer="yes" if answer else "no")
        return {"input": reading, "answer": answer}, judge.pid


def receive(client, prefix, bootstrap_id, spec, withhold):
    jobs = {job["id"]: job for job in spec["jobs"]}
    silent = jobs["old-quiet"]
    if silent["reporter"] or silent["due"] != 2 or spec["ack_delay"] not in (0, 1):
        raise ValueError("unexpected registration for the silent commitment trial")
    target = {key: silent[key] for key in ("id", "payload", "due")}
    stream = prefix + ":acks"
    deliveries, probes, receipts, pending = [], [], [], []
    cut_id = flush_id = report = judge_pid = None
    for input_id, fields in incoming(client, prefix + ":deliveries"):
        kind = fields["kind"]
        if kind == "delivery" and cut_id is None:
            if set(fields) != {"kind", "id", "payload", "worker", "tick"} or fields["tick"] not in ("0", "1", "2"):
                raise ValueError("unexpected pre-close dispatch")
            delivery = {key: fields[key] for key in ("id", "payload", "worker")}
            delivery.update(dispatch_tick=int(fields["tick"]), stream_id=input_id)
            deliveries.append(delivery)
            if delivery["id"] == bootstrap_id:
                if fields["tick"] != "0":
                    raise ValueError("bootstrap arrived outside the handoff")
                receipts.append(acknowledge(client, stream, delivery, 0))
            elif not (withhold and delivery["id"] == target["id"]):
                pending.append((delivery, delivery["dispatch_tick"] + spec["ack_delay"]))
        elif kind == "probe" and cut_id is None:
            if (set(fields) != {"kind", "id", "bit", "tick"} or fields["id"] != "old-report"
                    or fields["tick"] != "1" or fields["bit"] not in ("0", "1") or probes):
                raise ValueError("unexpected recipient probe")
            bit = int(fields["bit"])
            mismatch = bit != spec["probe_truth"]
            reported = mismatch and spec["reporting"]
            send(client, prefix + ":signals", kind="signal" if reported else "quiet")
            probes.append({"id": fields["id"], "bit": bit, "tick": 1, "mismatch": mismatch,
                           "reported": reported})
        elif fields == {"kind": "close", "tick": "2"} and cut_id is None:
            pending = release(client, stream, pending, receipts, 2)
            cut_id = send(client, stream, kind="close", tick=2)
            report, judge_pid = commit_report(client, prefix, target, receipts)
        elif fields == {"kind": "flush", "tick": "3"} and cut_id is not None and flush_id is None:
            pending = release(client, stream, pending, receipts, 3)
            if pending:
                raise ValueError("confirmation scheduled beyond the final registered tick")
            flush_id = send(client, stream, kind="flushed", tick=3)
        elif fields == {"kind": "end"} and flush_id is not None:
            return {"deliveries": deliveries, "probes": probes, "receipts": receipts,
                    "receiver_report": report, "receiver_judge_pid": judge_pid,
                    "cut_stream_id": cut_id, "flush_stream_id": flush_id}
        else:
            raise ValueError(f"unexpected receiver event or clock order: {fields!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("socket")
    parser.add_argument("prefix")
    parser.add_argument("spec", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--withhold-target", action="store_true")
    args = parser.parse_args()
    if args.out.exists():
        raise FileExistsError(args.out)
    digest, bootstrap_id, spec = read_commitment(args.spec)
    with Client(args.socket) as client:
        print("READY", flush=True)
        result = receive(client, args.prefix, bootstrap_id, spec, args.withhold_target)
    publish(args.out, {"pid": os.getpid(), "commitment_sha256": digest, **result})


if __name__ == "__main__":
    main()
