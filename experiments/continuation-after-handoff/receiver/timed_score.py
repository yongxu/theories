"""AI-written prospective evaluator of paired, real-time Redis subscriber receipts."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re


ID = re.compile(r"(?:0|[1-9]\d*)-(?:0|[1-9]\d*)\Z")
ARMS = {"fast": 20, "delayed": 550}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def command(row, role, expected_command=None):
    proc = row[role]
    require(proc["role"] == role, f"{role}: wrong process role")
    argv = proc["argv"]
    require(len(argv) >= 6 and Path(argv[0]).name == "redis-cli" and
            argv[1] == "-s" and argv[3:5] == ["-2", "--json"], f"{role}: wrong CLI")
    if expected_command is not None:
        require(argv[5:] == expected_command, f"{role}: unexpected command or arguments")
    require(type(proc["pid"]) is int and proc["pid"] > 0 and
            type(proc["start_ns"]) is int and type(proc["exit_ns"]) is int and
            0 < proc["start_ns"] <= proc["exit_ns"], f"{role}: invalid process identity or times")
    require(type(proc["returncode"]) is int and proc["returncode"] == 0 and
            proc["timed_out"] is False and proc["json_ok"] is True, f"{role}: unusable CLI result")
    output = json.loads(proc["stdout"])
    require(type(output) is type(proc["reply"]) and output == proc["reply"],
            f"{role}: parsed reply differs from stdout")
    return proc


def score_trial(row):
    require(row["error"] is None, f"runner error: {row['error']}")
    pair, arm = row["pair"], row["arm"]
    expected_first = "fast" if pair % 2 == 0 else "delayed"
    require(type(row["order"]) is int and row["order"] == int(arm != expected_first),
            "treatment order differs from registration")
    require((row["delay_ms"], row["short_ms"], row["long_ms"]) == (ARMS[arm], 180, 1800),
            "timing assignments differ from registration")
    stream, pending, payload = row["stream"], row["pending_key"], row["payload"]
    require(all(isinstance(x, str) and x for x in (stream, pending, payload)) and stream != pending,
            "invalid treatment keys or content")
    prior = command(row, "prior", ["RPUSH", pending, payload])
    short = command(row, "short", ["XREAD", "BLOCK", "180", "STREAMS", stream, "0-0"])
    long = command(row, "long", ["XREAD", "BLOCK", "1800", "STREAMS", stream, "0-0"])
    pub = command(row, "publish")
    require(pub["argv"][5] == "EVAL" and len(pub["argv"]) == 10 and
            pub["argv"][7:] == ["2", pending, stream], "publisher did not run the assigned transfer")
    procs = [prior, short, long, pub]
    require(len({p["pid"] for p in procs}) == 4 and
            len({p["argv"][2] for p in procs}) == 1, "workers or Redis sockets differ from setup")
    require(type(prior["reply"]) is int and prior["reply"] == 1, "predecessor did not register one job")
    require(row["blocked_clients"] == 2, "both subscribers were not registered before release")
    ready, target = row["ready_ns"], row["target_ns"]
    first_reader, second_reader = (short, long) if pair % 2 == 0 else (long, short)
    require(prior["exit_ns"] <= first_reader["start_ns"] <= second_reader["start_ns"] <= ready and
            ready <= pub["start_ns"] and target == ready + ARMS[arm] * 1_000_000,
            "registration, retirement or scheduled publication is inconsistent")
    started, ended = row["trial_start_ns"], row["trial_end_ns"]
    require(0 < started <= prior["start_ns"] and ended >= max(p["exit_ns"] for p in procs),
            "trial bounds do not include command observations")
    require(row["dispatch_slip_ns"] == pub["start_ns"] - target, "dispatch slip metadata inconsistent")
    require(all(isinstance(row[k], str) and row[k] for k in ("cli_version", "redis_version")),
            "missing Redis version evidence")
    sid = pub["reply"]
    require(isinstance(sid, str) and ID.fullmatch(sid), "publication lacks Redis stream ID")
    fields = [[sid, ["payload", payload]]]
    expected = [[stream, fields]]
    def receipt(p):
        if p["reply"] is None:
            return "timeout"
        return "received" if p["reply"] == expected else "unexpected"
    short_kind, long_kind = receipt(short), receipt(long)
    ledger_matches = row["ledger"] == fields and type(row["outstanding"]) is int and row["outstanding"] == 0
    expected_short = "received" if arm == "fast" else "timeout"
    met = ledger_matches and short_kind == expected_short and long_kind == "received"
    return {
        "pair": pair, "arm": arm, "order": row["order"], "status": "matched" if met else "deviated",
        "short": short_kind, "long": long_kind, "server_transfer_matches": ledger_matches,
        "stream": stream, "pending_key": pending, "payload": payload, "published_id": sid,
        "blocked_at_registration": row["blocked_clients"], "process_pids": {p["role"]: p["pid"] for p in procs},
        "trial_start_ns": started, "trial_end_ns": ended,
        "release_start_minus_target_ms": (pub["start_ns"] - target) / 1e6,
        "release_exit_minus_target_ms": (pub["exit_ns"] - target) / 1e6,
        "reader_elapsed_ms": {p["role"]: (p["exit_ns"] - p["start_ns"]) / 1e6 for p in (short, long)},
        "trial_elapsed_ms": (ended - started) / 1e6,
    }


def evaluate(rows):
    grouped = {}
    by_pair = []
    for row in rows:
        key = row["pair"], row["arm"]
        require(type(key[0]) is int and key[0] in range(8) and key[1] in ARMS, "unregistered trial")
        grouped.setdefault(key, []).append(row)
    trials = []
    used_keys = set()
    for pair in range(8):
        pair_rows = []
        for arm in ("fast", "delayed"):
            result = {"pair": pair, "arm": arm, "status": "invalid"}
            try:
                assigned = grouped.get((pair, arm), [])
                require(len(assigned) == 1, "missing or repeated assigned trial")
                scored = score_trial(assigned[0])
                keys = {scored["stream"], scored["pending_key"]}
                require(not used_keys.intersection(keys), "Redis keys reused across trials")
                used_keys.update(keys)
                result = scored
            except (KeyError, ValueError, TypeError, IndexError) as exc:
                result["reason"] = str(exc)
            trials.append(result)
            pair_rows.append(result)
        fast, slow = pair_rows
        if "invalid" in (fast["status"], slow["status"]):
            status = "invalid"
        elif fast["payload"] != slow["payload"]:
            status = "invalid"
        elif min(pair_rows, key=lambda r: r["order"])["trial_end_ns"] > max(
                pair_rows, key=lambda r: r["order"])["trial_start_ns"]:
            status = "invalid"
        else:
            status = "matched" if fast["status"] == slow["status"] == "matched" else "deviated"
        by_pair.append({"pair": pair, "status": status, "fast_short": fast.get("short"),
                        "delayed_short": slow.get("short"), "fast_long": fast.get("long"),
                        "delayed_long": slow.get("long")})
    pair_counts = Counter(p["status"] for p in by_pair)
    trial_counts = Counter(t["status"] for t in trials)
    by_arm = {}
    for arm in ARMS:
        assigned = [t for t in trials if t["arm"] == arm]
        by_arm[arm] = {"short": dict(Counter(t.get("short", "invalid") for t in assigned)),
                       "long": dict(Counter(t.get("long", "invalid") for t in assigned)),
                       "server_transfer_matches": sum(t.get("server_transfer_matches", False)
                                                      for t in assigned)}
    return {"verdict": "INVALID_INSTRUMENTATION" if pair_counts["invalid"] else
            ("SUPPORTED" if pair_counts["matched"] == 8 else "DEFEATED"),
            "assigned_trials": 16, "recorded_rows": len(rows), "assigned_pairs": 8,
            "trial_counts": dict(trial_counts), "pair_counts": dict(pair_counts),
            "by_arm": by_arm, "trials": trials, "pairs": by_pair}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("raw", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    rows = [json.loads(s) for s in args.raw.read_text().splitlines()]
    summary = evaluate(rows)
    with args.out.open("x") as dest:
        json.dump(summary, dest, sort_keys=True, indent=2)
        dest.write("\n")


if __name__ == "__main__":
    main()
