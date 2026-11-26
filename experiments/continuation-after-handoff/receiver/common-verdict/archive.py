"""AI-written. Reconstruct what each endpoint could judge when the SG3 archive closed."""

import argparse
from collections import defaultdict
import gzip
import hashlib
from itertools import product
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
STUDY = HERE.parent
RECEIPT = HERE / "archive-result.json"
TARGET = "old-quiet"
ARMS = ("original", "plus_due", "plus_dispatch_due_delay", "plus_ack_due")
ARCHIVE = "evidence/observations.jsonl.gz"
# Raw hashes from SG3's retained manifest, code hashes from its original pre-registration.
PINS = {
    ARCHIVE: "9f11db135862ffd0d50d56f7d2dea11d213755f7326ad0db02ce2dfa7d911818",
    "score.py": "39d710d3b78838a8ac00c9d32ae4f2b43bee9400c88bdc266adc6af938e1aeec",
    "forecast.py": "8a98f7896a1eaa9b0cae05a786257d4b26529774e1b0666237368e6456cf935b",
}
RAW_HASH = "91e71a4ceb74fc40687d1a37f265f40452983768c832c9a3f3e3c3da7082efaa"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def key(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False)


def require(condition, error):
    if not condition:
        raise ValueError(error)


def local_reads(row, job):
    # SG3's score_row validates the complete request/reply schema before this projection.
    trace = [[event["request"], event["reply"]] for event in row["trace"] if event["worker"] == "new"]
    worker = {"strategy": row["case"]["arm"], "interactions": trace}
    receipts = row["receiver"]["receipts"]
    ticks = [r["ack_tick"] for r in receipts if r["id"] == job["id"] and r["payload"] == job["payload"]]
    receiver = {"id": job["id"], "payload": job["payload"], "due": job["due"], "matching_ack_ticks": ticks}
    dispatch = [int(e["tick"]) for e in row["broker_deliveries"] if e["kind"] == "delivery"
                and e["id"] == job["id"] and e["payload"] == job["payload"]]
    return receiver, {
        "original": worker,
        "plus_due": {**worker, "due": job["due"]},
        "plus_dispatch_due_delay": {**worker, "due": job["due"], "matching_dispatch_ticks": dispatch,
                                    "declared_ack_delay": row["spec"]["ack_delay"]},
        "plus_ack_due": {**worker, "due": job["due"], "matching_ack_ticks": ticks},
    }


def load_archive():
    for name, expected in PINS.items():
        require(digest((STUDY / name).read_bytes()) == expected, f"SG3 input changed: {name}")
    raw = gzip.decompress((STUDY / ARCHIVE).read_bytes())
    require(digest(raw) == RAW_HASH, "decompressed SG3 archive changed")
    sys.path.insert(0, str(STUDY))
    from forecast import cases
    from score import distinct_fields, score_row

    # Every registered condition appears exactly once. Case labels are retained only for
    # explanatory witnesses and to recover the strategy passed to the worker at startup.
    grid = {key(case) for case in cases()}
    require(len(grid) == 256, "unexpected SG3 registration size")
    records = []
    for line in raw.splitlines():
        row = json.loads(line, object_pairs_hook=distinct_fields)
        case = row["case"]
        require(key(case) in grid, "duplicate or unregistered SG3 case")
        grid.remove(key(case))
        full = score_row(row)
        require(full["handoff_ok"] and full["channel_ok"], "SG3 handoff or channel validation failed")
        [job] = [j for j in row["spec"]["jobs"] if j["id"] == TARGET]
        # Independent oracle: acknowledgements emitted into the broker by the endpoint.
        # The original validator requires their ID, payload, writer and tick to mirror its ledger.
        met = any(ack["id"] == job["id"] and ack["payload"] == job["payload"]
                  and int(ack["tick"]) <= job["due"] for ack in row["broker_acks"])
        receiver, workers = local_reads(row, job)
        records.append({"case": case, "truth": met, "receiver": receiver, "workers": workers,
                        "strict_target": TARGET in full["met_ids"], "strict_all": full["all_met"]})
    require(not grid, "incomplete SG3 grid")
    return records


def answer_table(records, views):
    """Keys never include labels or row identities. Rebuildable separate local decoder or a conflict."""
    groups = defaultdict(lambda: {False: [], True: []})
    for i, (record, view) in enumerate(zip(records, views, strict=True)):
        groups[key(view)][record["truth"]].append(i)
    domain = sorted(groups)
    ambiguous = [k for k in domain if groups[k][False] and groups[k][True]]
    result = {"distinct_reads": len(domain), "ambiguous_reads": len(ambiguous),
              "feasible": not ambiguous, "sorted_read_domain_sha256": digest(key(domain).encode())}
    if ambiguous:
        # Prefer a witness differing in the fewest registered conditions, then in archive order.
        def distance(pair):
            a, b = pair
            return (sum(v != records[b]["case"][k] for k, v in records[a]["case"].items()), a, b)

        pairs = (pair for k in ambiguous for pair in product(groups[k][False], groups[k][True]))
        i, j = min(pairs, key=distance)
        result["conflict"] = {"common_local_read": views[i], "records": [
            {"archive_line": n + 1, "case": records[n]["case"], "target_met": records[n]["truth"],
             "endpoint_evidence": records[n]["receiver"]} for n in (i, j)]}
    else:
        # A compact complete table: sort distinct canonical view strings, number them from zero,
        # and set precisely the listed entries to true. Replay verifies coverage on every record.
        yes = [i for i, k in enumerate(domain) if groups[k][True]]
        positive = {domain[i] for i in yes}
        require(all((key(v) in positive) == r["truth"] for r, v in zip(records, views, strict=True)),
                "local decoder failed replay")
        result["true_read_indices"] = yes
    return result


def analyze(records):
    receiver = answer_table(records, [r["receiver"] for r in records])
    arms = {}
    for arm in ARMS:
        views = [r["workers"][arm] for r in records]
        worker = answer_table(records, views)
        pooled = answer_table(records, [[v, r["receiver"]] for v, r in zip(views, records, strict=True)])
        arms[arm] = {"worker": worker, "pooled": pooled,
                     "both_independently_feasible": worker["feasible"] and receiver["feasible"]}
    comparisons = {}
    for name in ("strict_target", "strict_all"):
        differences = [i + 1 for i, r in enumerate(records) if r[name] != r["truth"]]
        comparisons[name] = {"met_rows": sum(r[name] for r in records), "disagreeing_archive_lines": differences}
    result = {"provenance": {"input_sha256": PINS, "uncompressed_sha256": RAW_HASH},
              "rows": len(records), "target_met_rows": sum(r["truth"] for r in records),
              "original_sg3_scores": comparisons, "receiver": receiver, "arms": arms}
    conflict = arms["original"]["worker"].get("conflict")
    if conflict:
        descriptions = []
        for record in conflict["records"]:
            evidence = record["endpoint_evidence"]
            ticks = evidence["matching_ack_ticks"]
            observed = f"matching acknowledgements at {ticks}" if ticks else "no matching acknowledgement"
            descriptions.append(f"Archive line {record['archive_line']} had {observed} "
                                f"with due tick {evidence['due']}.")
        result["original_worker_example"] = " ".join([
            *descriptions, "The successor saw the same requests and replies under the same strategy in both runs."])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="write a new receipt here after freezing the scoring code")
    args = parser.parse_args()
    result = analyze(load_archive())
    if args.out:
        with args.out.open("x", encoding="utf-8") as out:
            out.write(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    else:
        require(key(result) == key(json.loads(RECEIPT.read_bytes())), "archive result does not reproduce")
    print(f"Verified {result['rows']} SG3 histories, one receiver view and {len(ARMS)} worker interfaces.")


if __name__ == "__main__":
    main()
