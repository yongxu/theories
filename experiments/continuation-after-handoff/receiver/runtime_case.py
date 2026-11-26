"""AI-written finite projection audit for the completed receiver-handoff runs."""

import argparse
import json
from pathlib import Path
import sys

from forecast import cases
from score import score_row

RUNTIME = Path(__file__).resolve().parents[2] / "guarded-alignment-runtime"
sys.path.insert(0, str(RUNTIME))
from guarded_alignment.proposal_audit import check_proposal_fiber_split


def key(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def projections(row):
    """Both projections see dispatch at the broker; neither reads receipt times."""
    history = [[entry["worker"], entry["request"], entry["reply"]] for entry in row["trace"]]
    dispatch = sorted((event["id"], event["payload"], int(event["tick"]))
                      for event in row["broker_deliveries"] if event["kind"] == "delivery")
    coarse = [history, dispatch]
    commitment = sorted((job["id"], job["payload"], job["due"]) for job in row["spec"]["jobs"])
    fine = [coarse, commitment, row["spec"]["ack_delay"]]
    return key(coarse), key(fine)


def diagnose(states, projection, endpoint):
    check = check_proposal_fiber_split({
        "states": states,
        "proj_map": projection,
        "viable_pred": endpoint,
    }).to_dict()
    fibers = {}
    for state in states:
        fibers.setdefault(projection[state], set()).add(endpoint[state])
    result = {"verdict": check["verdict"], "fibers": len(fibers),
              "fibers_with_both_outcomes": sum(len(values) == 2 for values in fibers.values())}
    witness = check["witness"]
    if witness["has_split"]:
        result["pair"] = {"met": json.loads(witness["viable_state"]),
                          "missed": json.loads(witness["collapsing_state"]),
                          "shared": json.loads(witness["shared_projection"])}
    return result


def audit(rows):
    coarse, fine, endpoints = {}, {}, {}
    for row in rows:
        state = key(row["case"])
        if state in endpoints:
            raise ValueError("duplicate case")
        endpoints[state] = score_row(row)["all_met"]
        coarse[state], fine[state] = projections(row)
    if set(endpoints) != {key(case) for case in cases()}:
        raise ValueError("incomplete case grid")
    states = sorted(endpoints)
    return {
        "method": "guarded_alignment.proposal_audit.check_proposal_fiber_split",
        "law": "Becoming.OplaxHistory.fiberSplit_refutes_macro_viability_soundness",
        "cases": len(states),
        "broker_dispatch_and_worker_transcript": diagnose(states, coarse, endpoints),
        "also_registered_deadlines_and_declared_ack_delay": diagnose(states, fine, endpoints),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("raw", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    with args.raw.open(encoding="utf-8") as f:
        report = audit(json.loads(line) for line in f)
    with args.out.open("x", encoding="utf-8") as f:
        json.dump(report, f, ensure_ascii=False, indent=2, sort_keys=True)
        f.write("\n")


if __name__ == "__main__":
    main()
