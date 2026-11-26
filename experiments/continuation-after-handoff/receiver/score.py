"""AI-written. Score registered client commitments against the receiving process's ledger."""

import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re

from forecast import cases, predict, spec


ARMS = ("local", "silenced", "periodic", "native")
STREAM_ID = re.compile(r"(0|[1-9][0-9]*)-(0|[1-9][0-9]*)")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"


def same(left, right):
    return canonical(left) == canonical(right)


def fields(obj, types, label):
    require(type(obj) is dict and obj.keys() == types.keys(), f"{label}: wrong fields")
    for name, kind in types.items():
        require(type(obj[name]) is kind, f"{label}.{name}: wrong type")


def distinct_fields(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, f"duplicate JSON key {key}")
        obj[key] = value
    return obj


def assess_clients(jobs, receipts, old_pid, new_pid):
    """Only an exact, once-only, on-time receipt from its assigned generation fulfills a job."""
    grouped = defaultdict(list)
    for receipt in receipts:
        grouped[receipt["id"]].append(receipt)
    obligations = {}
    for job in jobs:
        hits = grouped.pop(job["id"], [])
        failures = []
        status = {"due": job["due"], "cohort": job["cohort"], "reporter": job["reporter"],
                  "dispatch_ticks": [r["dispatch_tick"] for r in hits],
                  "ack_ticks": [r["ack_tick"] for r in hits]}
        if not hits:
            failures.append("missing")
        if len(hits) > 1:
            failures.append("duplicate")
        expected_pid = str(old_pid if job["cohort"] == "bootstrap" else new_pid)
        for reason, pred in (("wrong_payload", lambda r: r["payload"] != job["payload"]),
                             ("wrong_worker", lambda r: r["worker"] != expected_pid),
                             ("late", lambda r: r["ack_tick"] > job["due"])):
            if any(pred(r) for r in hits):
                failures.append(reason)
        status["failures"] = failures
        obligations[job["id"]] = status
    met = sorted(job_id for job_id, item in obligations.items() if not item["failures"])
    unmet = [job_id for job_id in obligations if job_id not in met]
    earliest = min((obligations[job_id]["due"] for job_id in unmet), default=None)
    first = sorted(job_id for job_id in unmet if obligations[job_id]["due"] == earliest)
    return {"jobs": obligations, "met_ids": met, "first_missed": first,
            "all_met": not unmet and not grouped, "unexpected_ids": sorted(grouped)}


def check_endpoint(row, specification):
    fields(row["receiver"], {"pid": int, "commitment_sha256": str, "receipts": list,
                             "probes": list, "ack_count": int}, "receiver")
    receiver = row["receiver"]
    require(receiver["pid"] > 0 and row["old_pid"] > 0 and row["new_pid"] > 0, "bad process identifier")
    digest = hashlib.sha256(canonical(specification).encode()).hexdigest()
    require(row["commitment_sha256"] == receiver["commitment_sha256"] == digest, "commitment digest mismatch")
    mirror = []
    previous = (0, 0)
    for receipt in receiver["receipts"]:
        fields(receipt, {"id": str, "payload": str, "worker": str, "dispatch_tick": int,
                         "ack_tick": int, "stream_id": str}, "receipt")
        stream_id = STREAM_ID.fullmatch(receipt["stream_id"])
        require(stream_id is not None, "missing or invalid Redis stream ID")
        current = tuple(map(int, stream_id.groups()))
        require(current > previous, "receiver entries must follow distinct ascending stream IDs")
        previous = current
        require(receipt["ack_tick"] >= receipt["dispatch_tick"] >= 0, "invalid receiver timestamps")
        mirror.append({"id": receipt["id"], "payload": receipt["payload"], "worker": receipt["worker"],
                       "tick": str(receipt["ack_tick"])})
    require(receiver["ack_count"] == len(mirror) and same(mirror, row["broker_acks"]),
            "receiver receipts and broker acknowledgements disagree")
    for probe in receiver["probes"]:
        fields(probe, {"id": str, "bit": int, "tick": int, "mismatch": bool, "reported": bool}, "receiver probe")
    emitted = row["broker_deliveries"]
    require(emitted and emitted[-1] == {"kind": "end"}, "delivery stream has no final stop marker")
    require(all(e.get("kind") in ("probe", "delivery") for e in emitted[:-1]), "unknown stream event")
    sender_deliveries = [e for e in emitted if e["kind"] == "delivery"]
    receiver_deliveries = [{"kind": "delivery", "id": r["id"], "payload": r["payload"],
                            "worker": r["worker"], "tick": str(r["dispatch_tick"])} for r in receiver["receipts"]]
    require(same(sender_deliveries, receiver_deliveries), "broker deliveries differ from observed receiver ledger")
    sender_probes = [e for e in emitted if e["kind"] == "probe"]
    receiver_probes = [{"kind": "probe", "id": p["id"], "bit": str(p["bit"]), "tick": str(p["tick"])}
                       for p in receiver["probes"]]
    require(same(sender_probes, receiver_probes), "sender and receiver probe records disagree")
    return assess_clients(specification["jobs"], receiver["receipts"], row["old_pid"], row["new_pid"])


REPLY = {"blocked": {"delivered": int, "pending": int},
         "bootstrap": {"delivered": int, "credits": int},
         "permissions": {"witness": bool, "grant": bool}, "dispatch": {"accepted": bool},
         "challenge": {"signal": bool}, "audit": {"drift": bool}, "correct": {"applied": bool}}


def check_trace(row):
    steps = defaultdict(list)
    retired = False
    for entry in row["trace"]:
        require(type(entry) is dict and set(entry) == {"worker", "request", "reply"}, "bad trace entry")
        worker, request, reply = entry["worker"], entry["request"], entry["reply"]
        require(worker in ("old", "new") and type(request) is dict, "bad trace worker/request")
        retired |= worker == "new"
        require(not (retired and worker == "old"), "predecessor trace after successor")
        op = request["op"]
        if op == "done":
            require(request == {"op": "done"} and reply in ({}, None), "bad done entry")
            continue
        require(op in REPLY, "unsupported trace operation")
        fields(reply, REPLY[op], op + " reply")
        expected = {"op": str}
        if op == "dispatch":
            expected["tick"] = int
        if op == "bootstrap":
            expected["repair"] = str
        fields(request, expected, op + " request")
        require((worker == "old") == (op in ("blocked", "bootstrap")), "worker/operation mismatch")
        steps[op].append((request, reply))
    return steps


def score_row(row):
    fields(row, {"case": dict, "spec": dict, "commitment_sha256": str, "receiver": dict,
                 "old_pid": int, "new_pid": int, "retired": bool, "trace": list,
                 "broker_acks": list, "broker_deliveries": list, "backlog": int, "redis_version": str,
                 "query_counts": dict, "old_ack_before_new": bool, "fresh_after_retirement": bool,
                 "clock_ns": dict}, "row")
    clocks = ("receiver_ready", "old_started", "old_ended", "bootstrap_ack_observed", "new_started", "fresh_offered")
    fields(row["clock_ns"], dict.fromkeys(clocks, int), "process clocks")
    ready, old_start, old_end, bootstrap_ack, new_start, fresh = (row["clock_ns"][k] for k in clocks)
    require(0 < ready < old_start < old_end < bootstrap_ack < new_start <= fresh,
            "episode order disagrees with process clocks")
    fields(row["query_counts"], dict.fromkeys(("challenge", "audit", "rebuild"), int), "query counts")
    require(all(n >= 0 for n in row["query_counts"].values()), "negative F1 query cost")
    c = row["case"]
    specification = spec(c)
    require(same(row["spec"], specification), "raw spec differs from registered obligations")
    result = check_endpoint(row, specification)
    steps = check_trace(row)
    jobs = result["jobs"]
    expected_backlog = sum(not item["dispatch_ticks"] for item in jobs.values())
    require(row["backlog"] == expected_backlog, "actual backlog disagrees with undelivered IDs")
    require(row["redis_version"], "Redis version missing")
    actual_pids = {row["old_pid"], row["new_pid"], row["receiver"]["pid"]}
    boot = steps["bootstrap"]
    blocked = steps["blocked"]
    result["handoff_ok"] = bool(row["retired"] and len(actual_pids) == 3
        and row["old_ack_before_new"] and row["fresh_after_retirement"]
        and len(boot) == len(blocked) == 1 and blocked[0][1]["delivered"] == 0
        and blocked[0][1]["pending"] >= 1 and boot[0][0]["repair"] == c["repair"]
        and boot[0][1] == {"credits": 1, "delivered": 1} and not jobs["bootstrap"]["failures"]
        and jobs["bootstrap"]["ack_ticks"] == [0])
    shifted = c["world"] == "swapped"
    expected_probe = [{"id": "old-report", "bit": int(not shifted), "tick": 1,
                       "mismatch": shifted, "reported": shifted and c["reporting"]}]
    witness = c["repair"] == "preserve"
    observed_channel = [{"signal": witness and shifted and c["reporting"]}]
    result["channel_ok"] = (same(row["receiver"]["probes"], expected_probe)
        and [r for _, r in steps["challenge"]] == observed_channel
        and [r for _, r in steps["permissions"]] == [{"grant": c["grant"], "witness": witness}]
        and all(r["drift"] == shifted for _, r in steps["audit"])
        and all(r["applied"] == c["grant"] for _, r in steps["correct"]))
    result["reported_ids"] = {p["id"] for p in row["receiver"]["probes"] if p["reported"]}
    result["trace"] = row["trace"]
    result["audit_calls"] = len(steps["audit"])
    counts = row["query_counts"]
    require(counts["challenge"] == len(steps["challenge"])
            and (counts["audit"] > 0) == bool(steps["audit"])
            and (counts["rebuild"] > 0) == any(r["applied"] for _, r in steps["correct"]),
            "F1 query counter inconsistent with actual calls")
    result["query_counts"] = counts
    result["backlog"] = row["backlog"]
    forecast = predict(c)
    mismatches = [key for key in ("met_ids", "first_missed", "all_met")
                  if not same(result[key], forecast[key])]
    for name, actual in (("dispatch_tick", "dispatch_ticks"), ("ack_tick", "ack_ticks")):
        ticks = [] if forecast[name] is None else [forecast[name]]
        if any(item[actual] != ticks for item in jobs.values() if item["cohort"] != "bootstrap"):
            mismatches.append(name)
    result["forecast_mismatches"] = mismatches
    result["aggregate_forecast"] = forecast["aggregate_forecast"]
    result["aggregate_false_positive"] = result["aggregate_forecast"] and not result["all_met"]
    return result


def tally(checks):
    checks = list(checks)
    return {"matched": sum(bool(x) for x in checks), "checked": len(checks),
            "supported": bool(checks) and all(checks)}


def analyze(rows):
    grid = list(cases())
    expected = {canonical(c) for c in grid}
    data = {}
    versions = set()
    for row in rows:
        key = canonical(row["case"])
        require(key in expected and key not in data, "unexpected or duplicate environment")
        data[key] = score_row(row)
        versions.add(row["redis_version"])
    require(expected == set(data), f"incomplete grid: missing {len(expected-set(data))} rows")

    def get(c, **changes):
        return data[canonical(dict(c, **changes))]

    anchor = dict(world="swapped", repair="preserve", grant=True, reporting=True,
                  urgent=True, ack_delay=0, arm="local")
    anchor_checks = {}
    for label, changes, success, ack_tick in (
            ("preserve_local", {}, True, 2),
            ("spend_local", {"repair": "spend"}, False, None),
            ("silenced", {"arm": "silenced"}, False, None),
            ("periodic", {"arm": "periodic"}, False, 3)):
        outcome = get(anchor, **changes)
        anchor_checks[label] = (outcome["all_met"] == success
                                and outcome["jobs"]["old-quiet"]["ack_ticks"] == ([] if ack_tick is None else [ack_tick]))
    periodic_anchor = get(anchor, arm="periodic")
    anchor_checks["periodic_delivers_every_job_with_only_quiet_missed"] = (
        periodic_anchor["backlog"] == 0 and periodic_anchor["first_missed"] == ["old-quiet"]
        and len(periodic_anchor["met_ids"]) == len(periodic_anchor["jobs"]) - 1)
    no_witness = [c for c in grid if c["world"] == "swapped" and c["grant"] and c["repair"] == "spend"
                  and c["reporting"] and c["arm"] == "local"]
    lost_witness = tally(get(c)["met_ids"] == ["bootstrap"] and get(c, arm="periodic")["backlog"] == 0
                         for c in no_witness)
    stable = tally(all(j["dispatch_ticks"] == [1] for j in get(c)["jobs"].values()
                       if j["cohort"] != "bootstrap") for c in grid if c["world"] == "intact")
    silent_cases = [c for c in grid if c["world"] == "swapped" and c["grant"] and not c["reporting"]
                    and not c["urgent"] and c["arm"] == "local"]
    refusal = [c for c in grid if c["world"] == "swapped" and not c["grant"]]
    channel = tally(v["channel_ok"] for v in data.values())
    quiet_vs_audit = tally(not get(c)["all_met"] and get(c, arm="periodic")["all_met"] for c in silent_cases)
    denied = tally(get(c)["met_ids"] == ["bootstrap"] for c in refusal)
    case_errors = [{"case": c, "fields": get(c)["forecast_mismatches"]} for c in grid if get(c)["forecast_mismatches"]]
    false_positives = [c for c in grid if get(c)["aggregate_false_positive"]]
    false_negative = sum(v["all_met"] and not v["aggregate_forecast"] for v in data.values())
    deadline = get(anchor, ack_delay=1)
    relaxed = get(anchor, ack_delay=1, urgent=False)
    timely = get(anchor)
    def example(result):
        quiet = result["jobs"]["old-quiet"]
        return {"old_quiet_due": quiet["due"], "old_quiet_dispatch_ticks": quiet["dispatch_ticks"],
                "old_quiet_ack_ticks": quiet["ack_ticks"], "all_met": result["all_met"],
                "first_missed": result["first_missed"], "backlog": result["backlog"]}
    result_example = {
        "fixed_fields": anchor, "urgent_delay0": example(timely),
        "urgent_delay1": example(deadline), "ordinary_delay1": example(relaxed),
        "identical_action_traces": same(timely["trace"], deadline["trace"]) and same(relaxed["trace"], deadline["trace"])}
    endpoint_witness = (result_example["identical_action_traces"] and timely["all_met"] and relaxed["all_met"]
                        and deadline["first_missed"] == ["old-quiet"] and deadline["backlog"] == 0)
    arms = {}
    for arm in ARMS:
        environments = [c for c in grid if c["arm"] == arm]
        successes = sum(get(c)["all_met"] for c in environments)
        joint = [get(c)["all_met"] and get(c, world="swapped")["all_met"] for c in environments if c["world"] == "intact"]
        arms[arm] = {"successes": successes, "episodes": len(environments), "joint_successes": sum(joint),
                     "joint_strata": len(joint), "audit_calls": sum(get(c)["audit_calls"] for c in environments),
                     "f1_query_counts": {op: sum(get(c)["query_counts"][op] for c in environments)
                                         for op in ("challenge", "audit", "rebuild")}}
    paired = {}
    for arm in ("local", "silenced", "periodic"):
        outcomes = Counter()
        for c in grid:
            if c["arm"] != arm:
                continue
            native, comparator = get(c, arm="native")["all_met"], get(c)["all_met"]
            outcomes["native_win" if native > comparator else "native_loss" if native < comparator else "tie"] += 1
        paired[arm] = {key: outcomes[key] for key in ("native_win", "native_loss", "tie")}

    account = defaultdict(Counter)
    actual_speech = defaultdict(Counter)
    quiet_only = []
    for c in grid:
        sc = get(c)
        for job_id, item in sc["jobs"].items():
            speech = "reported" if job_id in sc["reported_ids"] else "did_not_report"
            if job_id != "bootstrap":
                cell = actual_speech[item["cohort"] + "_" + speech]
                cell["issued"] += 1
                cell["met"] += int(not item["failures"])
            account[job_id]["issued"] += 1
            for status in item["failures"] or ["met"]:
                account[job_id][status] += 1
        if all(not i["failures"] for i in sc["jobs"].values() if i["reporter"]) and sc["jobs"]["old-quiet"]["failures"]:
            quiet_only.append(c)
    return {"episodes": len(data), "redis_versions": sorted(versions),
            "R1_retirement_and_first_repair": tally(v["handoff_ok"] for v in data.values()),
            "R2_controlled_repair_comparison": {"case": anchor, "checks": anchor_checks,
                                               "supported": all(anchor_checks.values())},
            "R3_recipient_signal_and_authority": {"channel": channel, "silent_local_vs_periodic": quiet_vs_audit,
                                                 "lost_witness_vs_periodic_dispatch": lost_witness, "intact_dispatch_at_one": stable,
                                                 "refused": denied, "supported": all(e["supported"] for e in (channel, quiet_vs_audit, lost_witness, denied, stable))},
            "R4_receiver_and_aggregate_forecasts": {"receiver_exact": tally(not v["forecast_mismatches"] for v in data.values()),
                "preregistered_totals_match": len(false_positives) == 16 and
                    [arms[a]["successes"] for a in ARMS] == [35, 32, 40, 41],
                "individual_mismatches": case_errors, "aggregate_false_positives": len(false_positives),
                "aggregate_false_negatives": false_negative, "false_positive_cases": false_positives,
                "first_missed_exact": tally("first_missed" not in v["forecast_mismatches"] for v in data.values()),
                "paired_witness": result_example, "same_route_deadline_or_delay_changes_outcome": endpoint_witness,
                "individual_forecast_supported": not case_errors, "aggregate_forecast_supported": not (false_positives or false_negative)},
            "R5_matched_controllers_and_client_burden": {"by_arm": arms, "native_paired": paired,
                "native_dominates_local_and_periodic_on_grid": all(not paired[a]["native_loss"] and paired[a]["native_win"]
                                                                   for a in ("local", "periodic")),
                "all_designated_reporters_met_but_old_quiet_missed": len(quiet_only),
                "by_job": dict(sorted(account.items())), "by_cohort_and_actual_reporting": dict(sorted(actual_speech.items()))}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("raw", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    with args.raw.open(encoding="utf-8") as source:
        results = analyze(json.loads(line, object_pairs_hook=distinct_fields) for line in source)
    with args.out.open("x", encoding="utf-8") as dst:
        json.dump(results, dst, indent=2, sort_keys=True)
        dst.write("\n")


if __name__ == "__main__":
    main()
