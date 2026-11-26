#!/usr/bin/env python3
"""Independent judges of the local view at the committed close. AI-written.

Start one process per judge. The runner supplies a single stripped view on stdin
and collects the flushed verdict. For the late arm it then delivers the held cut
packet on a second line and collects a delivery receipt. The verdict is final.
"""
import json
import sys


MODES = ("receiver", "baseline", "duplicate", "ack", "dispatch", "late")
ADDITIONS = {
    "receiver": {"acks"}, "baseline": set(), "duplicate": {"copied_flag"},
    "ack": {"acks"}, "dispatch": {"dispatches", "delay"}, "late": set(),
}
SUCCESSOR_REPLIES = {
    "permissions": {"witness", "grant"}, "dispatch": {"accepted"}, "challenge": {"signal"},
    "audit": {"drift"}, "correct": {"applied"},
}


def fields(item, names):
    if type(item) is not dict or item.keys() != names:
        raise ValueError("unexpected fields in local projection")


def tick(value):
    if type(value) is not int or value < 0:
        raise ValueError("expected a nonnegative logical tick")
    return value


def local_trace(trace, close):
    if type(trace) is not list:
        raise ValueError("expected an ordered list of successor requests and replies")
    for entry in trace:
        fields(entry, {"request", "reply"})
        request, reply = entry["request"], entry["reply"]
        if type(request) is not dict or request.get("op") not in SUCCESSOR_REPLIES:
            raise ValueError("unexpected successor operation")
        op = request["op"]
        fields(request, {"op", "tick"} if op == "dispatch" else {"op"})
        fields(reply, SUCCESSOR_REPLIES[op])
        if not all(type(value) is bool for value in reply.values()):
            raise ValueError("expected Boolean successor reply flags")
        if op == "dispatch" and tick(request["tick"]) > close:
            raise ValueError("dispatch request after the cut")


def record_ticks(records, target, close):
    if type(records) is not list:
        raise ValueError("expected a list of matching records")
    times = []
    for record in records:
        fields(record, {"id", "payload", "tick"})
        if record["id"] != target["id"] or record["payload"] != target["payload"]:
            raise ValueError("unexpected ID or payload in the target-only projection")
        time = tick(record["tick"])
        if time > close:
            raise ValueError("the cut packet contains a later logical record")
        times.append(time)
    return times


def decide(mode, view):
    allowed = {"target", "close"} | ADDITIONS[mode]
    if mode != "receiver":
        allowed.update(("strategy", "trace"))
    fields(view, allowed)
    target = view["target"]
    fields(target, {"id", "payload", "due"})
    if type(target["id"]) is not str or not target["id"] or type(target["payload"]) is not str:
        raise ValueError("invalid registered target")
    due, close = tick(target["due"]), tick(view["close"])
    if close < due:
        raise ValueError("the deadline has not closed")
    if mode != "receiver":
        if view["strategy"] != "local":
            raise ValueError("unexpected successor strategy")
        local_trace(view["trace"], close)
    if mode in ("receiver", "ack"):
        return any(t <= due for t in record_ticks(view["acks"], target, close))
    if mode == "dispatch":
        delay = tick(view["delay"])
        return any(t + delay <= due for t in record_ticks(view["dispatches"], target, close))
    if mode == "duplicate":
        signals = [e["reply"]["signal"] for e in view["trace"] if e["request"]["op"] == "challenge"]
        if len(signals) != 1 or view["copied_flag"] is not signals[0]:
            raise ValueError("the duplicate must be a copy of the local challenge flag")
    return any(e["request"] == {"op": "dispatch", "tick": 2} and e["reply"]["accepted"]
               for e in view["trace"])


def receive_line():
    line = sys.stdin.readline()
    if not line:
        raise ValueError("missing endpoint message")
    return json.loads(line)


def main(args):
    if len(args) != 1 or args[0] not in MODES:
        raise ValueError("expected one endpoint mode")
    mode = args[0]
    view = receive_line()
    print(json.dumps({"verdict": decide(mode, view)}), flush=True)
    if mode == "late":
        packet = receive_line()
        fields(packet, {"acks", "close"})
        if tick(packet["close"]) != view["close"]:
            raise ValueError("delayed packet belongs to a different cut")
        times = record_ticks(packet["acks"], view["target"], view["close"])
        print(json.dumps({"received_after_commit": True, "record_count": len(times)}), flush=True)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (ValueError, TypeError) as error:
        sys.exit(str(error))
