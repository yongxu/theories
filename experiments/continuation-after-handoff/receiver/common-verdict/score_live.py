"""Independently score the frozen two-endpoint experiment from registered obligations and Redis. AI-written."""
import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))
from forecast import spec
from score import STREAM_ID, canonical, check_trace, distinct_fields, fields, require, same

ARMS = ("baseline", "duplicate", "ack", "dispatch", "late")
FIXED = {"world": "swapped", "grant": True, "reporting": True, "urgent": True, "arm": "local"}
TARGET = "old-quiet"
DUE = 2


def stream_id(value):
    require(type(value) is str and STREAM_ID.fullmatch(value), "invalid Redis stream ID")
    return tuple(map(int, value.split("-")))


def projection(event):
    return {"id": event["id"], "payload": event["payload"], "tick": int(event["tick"])}


def match(events, job, kind):
    return [projection(e) for e in events if e["kind"] == kind
            and e["id"] == job["id"] and e["payload"] == job["payload"]]


def clock_order(clocks, names):
    times = [clocks[name] for name in names]
    require(all(type(t) is int and t > 0 for t in times)
            and all(x < y for x, y in zip(times, times[1:])), f"unexpected process order: {names}")


def inspect_handoff(row, case):
    original = spec(case)
    expected_digest = hashlib.sha256(canonical(original).encode()).hexdigest()
    receiver = row["receiver"]
    require(same(original, row["spec"]) and
            row["commitment_sha256"] == receiver["commitment_sha256"] == expected_digest,
            "registration differs from original obligations")
    require(all(row[k] is True for k in ("retired", "old_ack_before_new", "fresh_after_retirement")),
            "missing retired-to-fresh handoff")
    clock_order(row["clock_ns"], ("receiver_ready", "old_started", "old_ended", "bootstrap_ack_observed",
                                  "new_started", "fresh_offered", "new_ended", "cut_requested",
                                  "receiver_verdict_observed", "flush_requested", "receiver_ended"))
    steps = check_trace(row)
    require(steps["bootstrap"] == [({"op": "bootstrap", "repair": case["repair"]},
                                    {"delivered": 1, "credits": 1})]
            and len(steps["blocked"]) == 1 and steps["blocked"][0][1]["delivered"] == 0
            and steps["blocked"][0][1]["pending"] > 0, "bootstrap and prior block differ")
    require(set(row["worker_reports"]) == set(ARMS), "missing or unexpected worker judge")
    pids = [row["old_pid"], row["new_pid"], receiver["pid"], receiver["receiver_judge_pid"],
            *(r["pid"] for r in row["worker_reports"].values())]
    require(all(type(p) is int and p > 0 for p in pids) and len(pids) == len(set(pids)),
            "separate worker, client and judge processes were not witnessed")
    require(row["endpoint_pid"] == receiver["pid"], "endpoint PID differs between process and local receipt")
    require(bool(row["redis_version"]) and re.fullmatch(r"cv:[a-f0-9]{32}", row["namespace"]),
            "Redis namespace or version unavailable")
    return next(j for j in original["jobs"] if j["id"] == TARGET)


def cut_records(row, job):
    """Use the broker's raw, ordered ACK stream. The endpoint's ledger is a corroborating copy."""
    receiver = row["receiver"]
    entries = row["broker_ack_entries"]
    ids = [stream_id(e["stream_id"]) for e in entries]
    require(all(x < y for x, y in zip(ids, ids[1:])), "ACK stream IDs do not strictly increase")
    wire = [e["fields"] for e in entries]
    require(same(wire, row["broker_acks"]), "raw XRANGE differs from ACK rows")
    close = {"kind": "close", "tick": str(DUE)}
    flush = {"kind": "flushed", "tick": "3"}
    require(wire.count(close) == wire.count(flush) == 1 and wire[-1] == flush, "missing cut or flush")
    cut = wire.index(close)
    require(receiver["cut_stream_id"] == entries[cut]["stream_id"]
            and receiver["flush_stream_id"] == entries[-1]["stream_id"], "receiver cut IDs disagree with XRANGE")
    pre, post = wire[:cut], wire[cut + 1:-1]
    for group, lower, upper in ((pre, 0, DUE), (post, DUE + 1, 3)):
        for e in group:
            fields(e, dict.fromkeys(("kind", "tick", "id", "payload", "worker"), str), "ACK event")
            require(e["kind"] == "ack" and lower <= int(e["tick"]) <= upper, "ACK outside its observed window")
    bootstrap = next(j for j in row["spec"]["jobs"] if j["cohort"] == "bootstrap")
    require([e for e in pre if e["id"] == bootstrap["id"]] == [
        {"kind": "ack", "tick": "0", "id": bootstrap["id"], "payload": bootstrap["payload"],
         "worker": str(row["old_pid"])}], "predecessor bootstrap not acknowledged by original ID/payload")
    sender = row["broker_deliveries"]
    require(sender[-3:] == [close, {"kind": "flush", "tick": "3"}, {"kind": "end"}]
            and all(e["kind"] in ("delivery", "probe") and 0 <= int(e["tick"]) <= DUE for e in sender[:-3]),
            "sender's ordered clock markers or dispatch windows disagree")
    sender_entries = row["broker_delivery_entries"]
    sender_ids = [stream_id(e["stream_id"]) for e in sender_entries]
    require(same(sender, [e["fields"] for e in sender_entries]) and
            all(a < b for a, b in zip(sender_ids, sender_ids[1:])), "dispatch stream IDs inconsistent with XRANGE")
    deliveries = [e for e in sender if e["kind"] == "delivery"]
    incoming_ids = [e["stream_id"] for e in sender_entries if e["fields"]["kind"] == "delivery"]
    require(incoming_ids == [e["stream_id"] for e in receiver["deliveries"]], "source dispatch IDs lost at endpoint")
    probes = [e for e in sender if e["kind"] == "probe"]
    require(probes == [{"kind": "probe", "id": p["id"], "bit": str(p["bit"]), "tick": str(p["tick"])}
                       for p in receiver["probes"]] and
            row["broker_signals"] == [{"kind": "signal" if p["reported"] else "quiet"} for p in receiver["probes"]],
            "probe, receiver observation and published signal disagree")
    mirrors = [{"kind": "delivery", "id": e["id"], "payload": e["payload"],
                "worker": e["worker"], "tick": str(e["dispatch_tick"])} for e in receiver["deliveries"]]
    require(same(deliveries, mirrors), "dispatch wire and receiver delivery log disagree")
    delivery_ids = [stream_id(e["stream_id"]) for e in receiver["deliveries"]]
    require(all(x < y for x, y in zip(delivery_ids, delivery_ids[1:])), "unordered or duplicate incoming deliveries")
    expected = []
    for d in receiver["deliveries"]:
        is_boot = d["id"] == bootstrap["id"]
        require(d["worker"] == str(row["old_pid"] if is_boot else row["new_pid"]),
                "delivery worker inconsistent with handoff")
        if not (row["case"]["withhold"] and d["id"] == TARGET):
            expected.append({**d, "ack_tick": d["dispatch_tick"] + (0 if is_boot else row["spec"]["ack_delay"])})
    got = [{k: v for k, v in e.items() if k != "ack_stream_id"} for e in receiver["receipts"]]
    require(Counter(map(canonical, got)) == Counter(map(canonical, expected)),
            "observed dispatch-to-ACK schedule differs from registered delay and withholding intervention")
    mirrored_acks = [{"stream_id": e["ack_stream_id"], "fields": {"kind": "ack", "id": e["id"],
                       "payload": e["payload"], "worker": e["worker"], "tick": str(e["ack_tick"])}}
                     for e in receiver["receipts"]]
    require(same(mirrored_acks, [e for e in entries if e["fields"]["kind"] == "ack"]),
            "endpoint receipts do not describe the raw ACK stream")
    return match(pre, job, "ack"), match(post, job, "ack"), match(deliveries, job, "delivery")


def inspect_reports(row, job, acks, dispatches):
    target = {k: job[k] for k in ("id", "payload", "due")}
    shared = {"target": target, "close": DUE}
    receiver_view = {**shared, "acks": acks}
    r = row["receiver"]["receiver_report"]
    require(same(r["input"], receiver_view) and type(r["answer"]) is bool,
            "receiver's committed local packet or verdict malformed")
    stream_reports = row["broker_receiver_reports"]
    require(len(stream_reports) == 1, "receiver must publish exactly one verdict")
    wire = stream_reports[0]
    require(wire["kind"] == "verdict" and wire["answer"] == ("yes" if r["answer"] else "no")
            and same(json.loads(wire["input"], object_pairs_hook=distinct_fields), receiver_view),
            "receiver verdict stream differs from endpoint commitment")

    trace = [{"request": e["request"], "reply": e["reply"]} for e in row["trace"]
             if e["worker"] == "new" and e["request"]["op"] != "done"]
    require(all(e["request"].get("tick", 0) <= DUE for e in trace), "worker local trace crosses cutoff")
    common = {**shared, "strategy": "local", "trace": trace}
    signals = [e["reply"]["signal"] for e in trace if e["request"]["op"] == "challenge"]
    require(len(signals) == 1, "expected one observed challenge flag")
    allowed = {"baseline": common, "late": common, "duplicate": {**common, "copied_flag": signals[0]},
               "ack": {**common, "acks": acks},
               "dispatch": {**common, "dispatches": dispatches, "delay": row["spec"]["ack_delay"]}}
    clocks = row["clock_ns"]
    for mode, committed in row["worker_reports"].items():
        require(same(committed["input"], allowed[mode]) and type(committed["verdict"]) is bool,
                f"{mode}: local input leaked extra fields, omitted evidence, or verdict was not Boolean")
        t = committed["committed_ns"]
        require(type(t) is int and clocks["receiver_verdict_observed"] < t < clocks["flush_requested"],
                f"{mode}: worker verdict not committed before flush")
    reports = row["broker_worker_reports"]
    require([e["arm"] for e in reports] == list(ARMS), "Redis worker stream missing or reordered verdicts")
    ids = [stream_id(row["worker_reports"][m]["stream_id"]) for m in ARMS]
    require(all(a < b for a, b in zip(ids, ids[1:])), "worker verdict receipt IDs are unordered")
    for e in reports:
        m = e["arm"]
        committed = row["worker_reports"][m]
        require(e["kind"] == "verdict" and e["pid"] == str(committed["pid"])
                and e["answer"] == ("yes" if committed["verdict"] else "no")
                and same(json.loads(e["input"], object_pairs_hook=distinct_fields), allowed[m]),
                f"{m}: local verdict does not match independent raw Redis commitment")
    late = row["late_delivery"]
    times = {"commit": row["worker_reports"]["late"]["committed_ns"], "sent": late["sent_ns"],
             "heard": late["acknowledged_ns"], "flush": clocks["flush_requested"]}
    clock_order(times, ("commit", "sent", "heard", "flush"))
    require(same(late["input"], {"acks": acks, "close": DUE}) and
            same(late["reply"], {"received_after_commit": True, "record_count": len(acks)}),
            "held packet diverges from ordinary feed or was not received after commitment")
    return r, row["worker_reports"]


def validate(row):
    require(row.get("status") == "ok", f"transport failed: {row.get('error', 'missing successful status')}")
    require(row.get("run_kind") == "frozen-grid", "only registered fresh-grid histories may be scored")
    case = row["case"]
    require(set(case) == set(FIXED) | {"withhold", "ack_delay", "repair"} and
            all(same(case[k], v) for k, v in FIXED.items()) and type(case["withhold"]) is bool and
            type(case["ack_delay"]) is int and case["ack_delay"] in (0, 1) and
            case["repair"] in ("preserve", "spend"), "case outside registered support")
    job = inspect_handoff(row, case)
    acks, after, dispatches = cut_records(row, job)
    receiver, workers = inspect_reports(row, job, acks, dispatches)
    truth = any(a["tick"] <= job["due"] for a in acks)
    return {"case": case, "namespace": row["namespace"], "truth": truth, "at_close": acks,
            "after_close": after, "receiver": receiver, "workers": workers}


def tag(row):
    c = row["case"]
    return (c["repair"], c["ack_delay"], c["withhold"])


def table(rows, views):
    """Partition by a single declared local input. Outcomes and case identity never enter the key."""
    buckets = defaultdict(list)
    for row, view in zip(rows, views, strict=True):
        buckets[canonical(view)].append(row)
    domain = sorted(buckets)
    mixed = [v for v in domain if len({r["truth"] for r in buckets[v]}) > 1]
    result = {"distinct_reads": len(domain), "mixed_reads": len(mixed), "feasible": not mixed}
    if mixed:
        candidates = [(sum(x != y for x, y in zip(tag(a), tag(b))), tag(a), tag(b), v)
                      for v in mixed for a, b in combinations(buckets[v], 2) if a["truth"] != b["truth"]]
        _, left, right, v = min(candidates)
        result["conflict"] = {"shared_input": json.loads(v),
                              "cases": [{k: r[k] for k in ("case", "truth", "at_close", "after_close")}
                                        for r in buckets[v] if tag(r) in (left, right)]}
    else:
        result["true_read_indices"] = [i for i, v in enumerate(domain) if buckets[v][0]["truth"]]
    result["sorted_read_domain_sha256"] = hashlib.sha256(canonical(domain).encode()).hexdigest()
    return result


def slice_result(rows):
    truth = [r["truth"] for r in rows]
    rv = [r["receiver"]["input"] for r in rows]
    receiver_answers = [r["receiver"]["answer"] for r in rows]
    rt = table(rows, rv)
    arms = {}
    for mode in ARMS:
        views = [r["workers"][mode]["input"] for r in rows]
        decisions = [r["workers"][mode]["verdict"] for r in rows]
        jointly = [a == b == y for a, b, y in zip(decisions, receiver_answers, truth, strict=True)]
        result = {"worker_table": table(rows, views), "pooled_table": table(rows, list(zip(views, rv))),
                  "worker_correct": sum(a == y for a, y in zip(decisions, truth)),
                  "receiver_and_worker_correct": sum(jointly), "worker_yes": sum(decisions)}
        result["separate_tables_feasible"] = result["worker_table"]["feasible"] and rt["feasible"]
        if not all(jointly):
            i = jointly.index(False)
            result["first_joint_error"] = {"case": rows[i]["case"], "truth": truth[i],
                "worker_verdict": decisions[i], "receiver_verdict": receiver_answers[i]}
        arms[mode] = result
    return {"histories": len(rows), "target_met": sum(truth), "target_acks_through_cut": sum(len(r["at_close"]) for r in rows),
            "target_acks_after_cut": sum(len(r["after_close"]) for r in rows), "receiver_table": rt,
            "receiver_correct": sum(a == y for a, y in zip(receiver_answers, truth)), "arms": arms}


def summarize(validated):
    rows = sorted(validated, key=tag)
    require([tag(r) for r in rows] == list(product(("preserve", "spend"), (0, 1), (False, True))),
            "missing or duplicate registered episode in 2 × 2 × 2 grid")
    require(len({r["namespace"] for r in rows}) == len(rows), "process histories reused a Redis namespace")
    sections = {"all": slice_result(rows), "ordinary": slice_result([r for r in rows if not r["case"]["withhold"]]),
                "withholding": slice_result([r for r in rows if r["case"]["withhold"]])}
    def local_key(r, mode):
        return canonical(r["workers"][mode]["input"])

    all_rows, ordinary = sections["all"], sections["ordinary"]
    checks = {
        "receiver_committed_correct_in_all_cases": all_rows["receiver_correct"] == len(rows),
        "two_separate_ack_reports_correct_in_all_cases": all_rows["arms"]["ack"]["receiver_and_worker_correct"] == len(rows),
        "baseline_has_opposite_label_witness": not all_rows["arms"]["baseline"]["worker_table"]["feasible"],
        "duplicate_partition_matches_baseline": all((local_key(a, "baseline") == local_key(b, "baseline")) ==
            (local_key(a, "duplicate") == local_key(b, "duplicate")) for a, b in combinations(rows, 2)),
        "late_received_the_baseline_input": all(local_key(r, "late") == local_key(r, "baseline") for r in rows),
        "duplicate_and_late_committed_the_baseline_answer": all(
            r["workers"][m]["verdict"] == r["workers"]["baseline"]["verdict"] for r in rows for m in ("duplicate", "late")),
        "dispatch_correct_on_ordinary_histories": ordinary["arms"]["dispatch"]["receiver_and_worker_correct"] == ordinary["histories"],
        "withholding_creates_dispatch_collision": any(
            a["case"]["withhold"] != b["case"]["withhold"] and tag(a)[:2] == tag(b)[:2] and
            local_key(a, "dispatch") == local_key(b, "dispatch") and a["truth"] != b["truth"]
            for a, b in combinations(rows, 2)),
        "pooled_reads_suffice_on_this_support": all(v["pooled_table"]["feasible"] for v in all_rows["arms"].values()),
    }
    baseline_rule = lambda r: any(e["request"] == {"op": "dispatch", "tick": DUE} and e["reply"]["accepted"]
                                  for e in r["workers"]["baseline"]["input"]["trace"])
    checks["baseline_implements_registered_rule"] = all(r["workers"]["baseline"]["verdict"] == baseline_rule(r) for r in rows)
    deviations = [k for k, v in checks.items() if not v]
    return {"status": "deviation" if deviations else "passed", "checks": checks,
            "first_deviation": deviations[0] if deviations else None, "sections": sections}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("raw", type=Path)
    parser.add_argument("--out", type=Path, help="write a new score file, including any discrepancy")
    args = parser.parse_args()
    index, case, raw_hash = None, None, None
    try:
        records = []
        raw_bytes = args.raw.read_bytes()
        raw_hash = hashlib.sha256(raw_bytes).hexdigest()
        data = gzip.decompress(raw_bytes) if raw_bytes.startswith(b"\x1f\x8b") else raw_bytes
        for index, line in enumerate(data.splitlines(), 1):
            row = json.loads(line, object_pairs_hook=distinct_fields)
            case = row.get("case")
            records.append(validate(row))
        index, case = None, None
        report = summarize(records)
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError, EOFError) as exc:
        report = {"status": "invalid_evidence", "first_deviation": str(exc), "raw_line": index, "case": case}
    if raw_hash is not None:
        report["raw_sha256"] = raw_hash
    serialized = json.dumps(report, sort_keys=True, ensure_ascii=False, indent=2) + "\n"
    if args.out:
        with args.out.open("x", encoding="utf-8") as stream:
            stream.write(serialized)
    else:
        print(serialized, end="")
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
