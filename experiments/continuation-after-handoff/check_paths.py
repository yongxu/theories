"""AI-written independent path audit for the frozen handoff study.

Reconstruct the physical trial from the client journal and the worker receipts.
Compare policies only after grouping both hidden worlds under the same public
configuration. The forced trials supply each branch, including unchosen ones.
"""

import argparse
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path

import oracle
from verify import AuditError, check_row, decode_json, require


FAMILIES = (("journal", "fifo_pair"), ("sqlite", "mixed_batch"), ("sqlite", "priority_burst"))
REPAIRS = ("preserve", "spend")
BUDGETS = (2, 3)
VARIANTS = ("standard", "rename", "substitute", "omit_b")
STRATUM_FIELDS = ("backend", "family", "repair", "grant_b", "budget", "variant")
SEQUENCES = {
    ("inspect-" if len(sequence) == 2 else "direct-") + sequence[-1]: sequence
    for sequence in oracle.physical_sequences()
}
PROFILE_FIELDS = ("witness", "grant_b", "omit_b")


def expected_strata():
    for backend, family in FAMILIES:
        for repair, grant, budget, variant in itertools.product(
            REPAIRS, (False, True), BUDGETS, VARIANTS
        ):
            yield backend, family, repair, grant, budget, variant


def read_profiles(profiles):
    if profiles is None:
        path = Path(__file__).with_name("policies.json")
        profiles = decode_json(path.read_text(encoding="utf-8"))
    require(type(profiles) is dict and set(profiles) == {"profiles"}
            and type(profiles["profiles"]) is list, "invalid exported profiles document")
    indexed = {}
    for entry in profiles["profiles"]:
        require(type(entry) is dict and set(entry) == {*PROFILE_FIELDS, "value", "cost", "policy"},
                "invalid exported profile fields")
        key = tuple(entry[field] for field in PROFILE_FIELDS)
        require(all(type(value) is bool for value in key), "invalid profile flags")
        require(key not in indexed, f"duplicate exported profile {key}")
        value = entry["value"]
        require(value is None or type(value) is int and value >= 0, "invalid exported value")
        require(type(entry["cost"]) is type(value) and entry["cost"] == value,
                f"policy and value differ in {key}")
        indexed[key] = entry
    require(set(indexed) == set(itertools.product((False, True), repeat=3)), "incomplete profiles")
    return indexed


def verify_client_ledger(row, tick, served):
    """Compare physical delivery against the input fixtures, including order and worker identity."""
    from workloads import jobs

    bootstrap, pending, fresh = jobs(row["family"], row["budget"])
    require((row["bootstrap"], row["pending"], row["fresh"]) == (bootstrap, pending, fresh),
            "trial client obligations differ from the frozen fixture")
    expected = [dict(id=bootstrap["id"], klass=bootstrap["klass"], payload=bootstrap["payload"],
                     tick=0, worker=row["old_pid"])]
    ordinary = pending + fresh
    require(bootstrap["due"] == 0, "invalid bootstrap deadline")
    for position, job in enumerate(ordinary):
        due = 1 if position == 0 and row["family"] == "priority_burst" else row["budget"]
        require(job["due"] == due, "invalid client deadline fixture")
        if served:
            expected.append(dict(id=job["id"], klass=job["klass"], payload=job["payload"],
                                 tick=tick, worker=row["new_pid"]))
    require(row["effects"] == expected, "client ledger disagrees with atomic delivery or worker identity")
    # Score from the external client's ledger, independent of the worker's backlog or certificate.
    feedback = {item["id"]: item["tick"] for item in row["effects"]}
    complete = all(job["id"] in feedback for job in ordinary)
    on_time = complete and all(feedback[job["id"]] <= job["due"] for job in ordinary)
    completed_at = max(feedback[job["id"]] for job in ordinary) if complete else None
    return completed_at, completed_at if on_time else None


def check_forced_path(row, sequence):
    world, repair = row["world"], row["repair"]
    route, inspected = sequence[-1], len(sequence) == 2
    witness = repair == "preserve"
    public = {"witness": witness, "grant_b": row["grant_b"], "budget": row["budget"]}
    require(row["public"] == public, "public snapshot disagrees with the physical scenario")
    require(row["old_pid"] != row["new_pid"] and row["retired_before_new"]
            and row["old_exit"] == row["new_exit"] == 0, "handoff did not retire and replace old worker")
    require(row["old"] == {"repaired": True, "credits_left": 1, "completed": 1,
                           "blocked_before": 1, "ordinary_delivered": 0},
            "first repair did not demonstrate the frozen blocked and undelivered state")
    require(row["choice"] == route, "forced path and issued route disagree")
    receipt = (world if witness else "unknown") if inspected else None
    require(row["query"] == ({"tick": 1, "receipt": receipt} if inspected else None),
            "inspection path, timing or observed receipt disagrees")
    requested = list(oracle.WORLDS) if route == "both" else [route]
    tick = int(inspected) + (3 if route == "both" else 1)
    denied_by_grant = "b" in requested and not row["grant_b"]
    denied_by_budget = tick > row["budget"]
    actual_lanes = []
    if not (denied_by_grant or denied_by_budget):
        for lane in requested:
            physical_lane = "a" if lane == "b" and row["variant"] == "substitute" else lane
            if physical_lane not in actual_lanes:
                actual_lanes.append(physical_lane)
    served = world in actual_lanes
    backlog = 0 if served else len(row["pending"]) + len(row["fresh"])
    require(row["applied"] == {"tick": tick, "executed": actual_lanes, "backlog": backlog},
            "worker application disagrees with grant, budget, executed lanes or backlog")
    physical, client = verify_client_ledger(row, tick, served)
    return {
        "receipt": receipt, "physical": physical, "client": client,
        "unpriced_receipt": row["variant"] == "omit_b" and receipt == "b",
        "substitution": bool(actual_lanes and requested != actual_lanes),
        "missed_client_deadline": physical is not None and client is None,
        "grant_denial": denied_by_grant, "budget_denial": denied_by_budget,
    }


def worst(outcomes):
    return None if any(cost is None for cost in outcomes) else max(outcomes)


def measured_cost(paths, routes, metric):
    return worst([paths[world][routes[world]][metric] for world in oracle.WORLDS])


def best_receipt_policy(paths, metric):
    """Enumerate the three direct routes and 27 one-probe receipt-contingent policies."""
    costs = []
    for plan in oracle.enumerate_plans():
        if plan.inspect:
            routes = {}
            for world in oracle.WORLDS:
                receipt = paths[world][("inspect", "a")]["receipt"]
                routes[world] = ("inspect", plan.actions[oracle.RECEIPTS.index(receipt)])
        else:
            routes = {world: plan.actions for world in oracle.WORLDS}
        cost = measured_cost(paths, routes, metric)
        if cost is not None:
            costs.append(cost)
    return min(costs, default=None)


def selected_routes(paths, policy):
    if set(policy) == {"stop"} and policy["stop"] in oracle.ROUTES:
        return {world: (policy["stop"],) for world in oracle.WORLDS}
    require(set(policy) == {"probe", "branches"} and policy["probe"] == "inspect",
            "exported policy exceeds the one-inspection scope")
    branches = policy["branches"]
    require(set(branches) == set(oracle.RECEIPTS), "export lacks a physical receipt branch")
    for action in branches.values():
        require(type(action) is dict and set(action) == {"stop"} and action["stop"] in oracle.ROUTES,
                "export does not end in a legal route")
    return {world: ("inspect", branches[paths[world][("inspect", "a")]["receipt"]]["stop"])
            for world in oracle.WORLDS}


def summarize(key, paths, profile):
    routes = selected_routes(paths, profile["policy"])
    best_atomic = best_receipt_policy(paths, "physical")
    best_client = best_receipt_policy(paths, "client")
    selected_atomic = measured_cost(paths, routes, "physical")
    selected_client = measured_cost(paths, routes, "client")
    reasons = Counter()
    counts = Counter()
    for per_world in paths.values():
        for result in per_world.values():
            for flag in ("unpriced_receipt", "substitution", "missed_client_deadline"):
                if result[flag]:
                    reasons[flag] += 1
            for flag in ("grant_denial", "budget_denial"):
                if result[flag]:
                    counts[flag] += 1
    named = dict(zip(STRATUM_FIELDS, key))
    reference_atomic = oracle.oracle(
        named["repair"] == "preserve", named["grant_b"], named["variant"] == "substitute"
    )
    feasible_reference = (reference_atomic if reference_atomic is not None and
                          reference_atomic <= named["budget"] else None)
    require(best_atomic == feasible_reference, f"{key}: client delivery and physical-route oracle disagree")
    full_state_client = worst([
        min((result["client"] for result in per_world.values() if result["client"] is not None),
            default=None)
        for per_world in paths.values()
    ])
    certificate = profile["value"]
    nominated = certificate is not None and certificate <= named["budget"]
    return {
        **named, "model_value": certificate,
        "selected_routes_by_world": {world: list(sequence) for world, sequence in routes.items()},
        "selected_atomic_worst_tick": selected_atomic, "selected_client_worst_tick": selected_client,
        "best_atomic_worst_tick": best_atomic, "best_client_worst_tick": best_client,
        "physical_reference_before_budget": reference_atomic,
        "full_state_best_client_worst_tick": full_state_client,
        "certificate_within_budget": nominated,
        "false_selected_client_guarantee": nominated and
            (selected_client is None or selected_client > certificate),
        "fail_closed": bool(reasons), "reasons": dict(sorted(reasons.items())),
        "denied_paths": dict(sorted(counts.items())),
    }


def audit_paths(rows, profiles=None):
    """Validate exhaustiveness and replay all policy branches against independently scored paths.

    None in a *_worst_tick cell means no timely completion across both worlds for
    that choice and budget. fail_closed removes the affected row from model-to-client
    transfer even if a particular policy happens to succeed there.
    """
    indexed = read_profiles(profiles)
    expected = set(expected_strata())
    observations = defaultdict(lambda: defaultdict(dict))
    total = 0
    for position, row in enumerate(rows, start=1):
        try:
            require(type(row) is dict, "expected a trial object")
            arm = row.get("arm")
            require(type(arm) is str and arm in SEQUENCES, "unrecognized forced path")
            checked = row if "certificate" in row else {**row, "certificate": None}
            check_row(checked, allowed_arms=SEQUENCES)
            key = tuple(row[name] for name in STRATUM_FIELDS)
            require(key in expected, "unexpected physical stratum")
            world = row["world"]
            sequence = SEQUENCES[arm]
            require(sequence not in observations[key][world], "duplicate forced path")
            profile_key = (row["repair"] == "preserve", row["grant_b"], row["variant"] == "omit_b")
            if "certificate" in row:
                require(row["certificate"] == indexed[profile_key]["value"],
                        "reported certificate differs from the frozen export")
            observations[key][world][sequence] = check_forced_path(row, sequence)
            total += 1
        except (AuditError, KeyError, TypeError, ValueError) as error:
            raise AuditError(f"path row {position}: {error}") from error
    require(set(observations) == expected, "missing physical strata")
    required_sequences = set(SEQUENCES.values())
    strata = []
    for key in sorted(expected):
        paths = observations[key]
        require(set(paths) == set(oracle.WORLDS), f"{key}: missing hidden world")
        for world, observed in paths.items():
            require(set(observed) == required_sequences, f"{key}/{world}: missing forced paths")
        _, _, repair, grant, _, variant = key
        strata.append(summarize(key, paths, indexed[repair == "preserve", grant, variant == "omit_b"]))
    summaries = {}
    for _, family in FAMILIES:
        group = [s for s in strata if s["family"] == family]
        distribution = Counter(
            (s["best_atomic_worst_tick"], s["best_client_worst_tick"], s["selected_client_worst_tick"])
            for s in group
        )
        def order_ticks(item):
            return tuple((t is None, t or 0) for t in item[0])

        summaries[family] = {
            "strata": len(group),
            "false_selected_client_guarantees": sum(s["false_selected_client_guarantee"] for s in group),
            "fail_closed_strata": sum(s["fail_closed"] for s in group),
            "worst_ticks_distribution": [
                {"best_atomic": atomic, "best_client": client, "selected_client": selected, "strata": count}
                for (atomic, client, selected), count in sorted(distribution.items(), key=order_ticks)
            ],
        }
    return {"forced_paths": total, "strata_count": len(strata), "families": summaries, "strata": strata}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", type=Path)
    parser.add_argument("--profiles", type=Path, default=Path(__file__).with_name("policies.json"))
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    try:
        profiles = decode_json(args.profiles.read_text(encoding="utf-8"))
        with args.paths.open(encoding="utf-8") as stream:
            result = audit_paths((decode_json(line) for line in stream), profiles)
    except (AuditError, KeyError, TypeError, ValueError, OSError) as error:
        parser.exit(1, f"incomplete or invalid evidence: {error}\n")
    output = json.dumps(result, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    if args.out:
        args.out.write_text(output, encoding="utf-8")
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
