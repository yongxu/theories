"""AI-written independent receipt scorer for the local handoff experiment."""

import argparse
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path


ARMS = ("lean", "drain", "overlap", "native")
BACKENDS = ("journal", "sqlite")
WORLDS = ("a", "b")
ROUTES = (*WORLDS, "both")
VARIANTS = ("standard", "rename", "substitute", "omit_b")
CASE_FIELDS = ("backend", "family", "world", "repair", "grant_b", "budget", "variant")
ROW_FIELDS = set(CASE_FIELDS) | {
    "arm", "bootstrap", "pending", "fresh", "old_pid", "new_pid", "old_exit",
    "new_exit", "retired_before_new", "old", "public", "query", "choice",
    "applied", "effects", "certificate",
}
JOB_FIELDS = {"id", "klass", "payload", "due"}
EFFECT_FIELDS = {"id", "klass", "payload", "tick", "worker"}


class AuditError(ValueError):
    """Malformed or incomplete evidence cannot support a reported result."""


def require(condition, message):
    if not condition:
        raise AuditError(message)


def fields(value, names, location):
    require(type(value) is dict, f"{location}: expected an object")
    require(set(value) == set(names), f"{location}: mismatching fields {sorted(set(value) ^ set(names))}")


def integer(value, location, minimum=0):
    require(type(value) is int and value >= minimum, f"{location}: invalid integer {value!r}")


def boolean(value, location):
    require(type(value) is bool, f"{location}: expected true or false")


def member(value, allowed, location):
    require(type(value) is str and value in allowed, f"{location}: invalid value {value!r}")


def string(value, location):
    require(type(value) is str and value != "", f"{location}: expected nonempty text")


def array(value, location):
    require(type(value) is list, f"{location}: expected an array")


def job(item, location):
    fields(item, JOB_FIELDS, location)
    for name in ("id", "klass", "payload"):
        string(item[name], f"{location}.{name}")
    integer(item["due"], f"{location}.due")


def check_effect(effect, location):
    fields(effect, EFFECT_FIELDS, location)
    for name in ("id", "klass", "payload"):
        string(effect[name], f"{location}.{name}")
    integer(effect["tick"], f"{location}.tick")
    integer(effect["worker"], f"{location}.worker", minimum=1)


FAMILIES = {"fifo_pair": "journal", "mixed_batch": "sqlite", "priority_burst": "sqlite"}
RECEIPTS = (*WORLDS, "unknown")


def check_row(row, allowed_arms=ARMS):
    fields(row, ROW_FIELDS, "trial")
    member(row["backend"], BACKENDS, "backend")
    member(row["family"], FAMILIES, "family")
    require(FAMILIES[row["family"]] == row["backend"], "unknown family/backend pairing")
    member(row["world"], WORLDS, "world")
    member(row["repair"], ("preserve", "spend"), "repair")
    boolean(row["grant_b"], "grant_b")
    member(row["variant"], VARIANTS, "variant")
    member(row["arm"], allowed_arms, "arm")
    integer(row["budget"], "budget")
    require(row["budget"] in (2, 3), "invalid budget")
    job(row["bootstrap"], "bootstrap")
    for cohort in ("pending", "fresh"):
        array(row[cohort], cohort)
        require(row[cohort], f"{cohort}: no issued jobs")
        for index, item in enumerate(row[cohort]):
            job(item, f"{cohort}[{index}]")
    issued = [row["bootstrap"], *row["pending"], *row["fresh"]]
    require(len({j["id"] for j in issued}) == len(issued), "duplicate job in source obligations")
    for key in ("old_pid", "new_pid"):
        integer(row[key], key, minimum=1)
    for key in ("old_exit", "new_exit"):
        require(type(row[key]) is int, f"{key}: expected process exit status")
    boolean(row["retired_before_new"], "retired_before_new")
    old = row["old"]
    fields(old, {"repaired", "credits_left", "completed", "ordinary_delivered", "blocked_before"}, "old")
    boolean(old["repaired"], "old.repaired")
    integer(old["credits_left"], "old.credits_left")
    integer(old["completed"], "old.completed")
    integer(old["ordinary_delivered"], "old.ordinary_delivered")
    integer(old["blocked_before"], "old.blocked_before")
    public = row["public"]
    fields(public, {"witness", "grant_b", "budget"}, "public")
    boolean(public["witness"], "public.witness")
    boolean(public["grant_b"], "public.grant_b")
    integer(public["budget"], "public.budget")
    if row["query"] is not None:
        fields(row["query"], {"receipt", "tick"}, "query")
        member(row["query"]["receipt"], RECEIPTS, "query.receipt")
        integer(row["query"]["tick"], "query.tick")
    member(row["choice"], ROUTES, "choice")
    receipt = row["applied"]
    fields(receipt, {"tick", "executed", "backlog"}, "applied")
    integer(receipt["tick"], "applied.tick")
    integer(receipt["backlog"], "applied.backlog")
    array(receipt["executed"], "applied.executed")
    for route in receipt["executed"]:
        member(route, WORLDS, "applied.executed")
    require(len(receipt["executed"]) == len(set(receipt["executed"])), "repeated executed route")
    if row["certificate"] is not None:
        integer(row["certificate"], "certificate")
    array(row["effects"], "effects")
    for index, effect in enumerate(row["effects"]):
        check_effect(effect, f"effects[{index}]")


def score(row, allowed_arms=ARMS):
    """Score issued obligations from the separate client-effect ledger; no policy oracle."""
    check_row(row, allowed_arms)
    effects = defaultdict(list)
    for effect in row["effects"]:
        effects[effect["id"]].append(effect)
    by_class = defaultdict(Counter)
    failed = defaultdict(list)
    cohorts = {}
    issued_ids = set()
    for cohort, issued in (("bootstrap", [row["bootstrap"]]), ("pending", row["pending"]), ("fresh", row["fresh"])):
        passed = 0
        for item in issued:
            identifier = item["id"]
            issued_ids.add(identifier)
            observed = effects.get(identifier, [])
            problems = []
            if not observed:
                problems.append("missing")
            if len(observed) > 1:
                problems.append("duplicate")
            if any(e["payload"] != item["payload"] or e["klass"] != item["klass"] for e in observed):
                problems.append("mismatched")
            if any(e["tick"] > item["due"] for e in observed):
                problems.append("late")
            expected_pid = row["old_pid"] if cohort == "bootstrap" else row["new_pid"]
            expected_tick = 0 if cohort == "bootstrap" else row["applied"]["tick"]
            if any(e["worker"] != expected_pid for e in observed):
                problems.append("wrong_worker")
            if any(e["tick"] != expected_tick for e in observed):
                problems.append("wrong_tick")
            tally = by_class[item["klass"]]
            tally["issued"] += 1
            if problems:
                tally["failed"] += 1
                for problem in problems:
                    failed[problem].append(identifier)
                    tally[problem] += 1
            else:
                passed += 1
                tally["met"] += 1
        cohorts[cohort] = {"issued": len(issued), "met": passed}
    extra = sorted(set(effects) - issued_ids)
    old_ok = row["old"] == {
        "repaired": True, "credits_left": 1, "completed": 1, "ordinary_delivered": 0, "blocked_before": 1
    }
    retired = row["old_pid"] != row["new_pid"] and row["retired_before_new"] and row["old_exit"] == 0
    successor_clean = row["new_exit"] == 0
    applied = row["applied"]
    # A rejected over-budget request consumes logical time even when it yields no effects.
    in_budget = applied["tick"] <= row["budget"]
    return {
        "success": bool(not failed and not extra and retired and successor_clean and old_ok
                        and in_budget and applied["backlog"] == 0),
        "retired": retired,
        "old_recovery_ok": old_ok,
        "successor_clean": successor_clean,
        "in_budget": in_budget,
        "cost": applied["tick"],
        "request_rejected": len(applied["executed"]) == 0,
        "backlog": applied["backlog"],
        "failures": dict(failed),
        "unexpected_ids": extra,
        "cohorts": cohorts,
        "by_class": {key: dict(value) for key, value in sorted(by_class.items())},
    }


def decode_json(line):
    def unique_pairs(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, f"Duplicate JSON key {key!r}")
            result[key] = value
        return result

    def reject_constant(token):
        raise AuditError(f"Invalid JSON number {token}")

    return json.loads(line, object_pairs_hook=unique_pairs, parse_constant=reject_constant)


def stop_action(node, location):
    fields(node, {"stop"}, location)
    member(node["stop"], ROUTES, location)
    return node["stop"]


def index_profiles(profiles):
    fields(profiles, {"profiles"}, "profile export")
    array(profiles["profiles"], "profiles")
    index = {}
    for profile in profiles["profiles"]:
        fields(profile, {"witness", "grant_b", "omit_b", "value", "cost", "policy"}, "profile")
        key = tuple(profile[k] for k in ("witness", "grant_b", "omit_b"))
        for flag in key:
            boolean(flag, "profile flag")
        require(key not in index, f"duplicate profile {key}")
        for name in ("value", "cost"):
            if profile[name] is not None:
                integer(profile[name], f"profile {name}")
        require(profile["cost"] == profile["value"], f"exported policy cost/value disagreement for {key}")
        policy = profile["policy"]
        if type(policy) is dict and "stop" in policy:
            stop_action(policy, "profile.policy")
        else:
            fields(policy, {"probe", "branches"}, "profile.policy")
            require(policy["probe"] == "inspect", "unknown profile probe")
            fields(policy["branches"], RECEIPTS, "profile.policy.branches")
            for receipt in RECEIPTS:
                stop_action(policy["branches"][receipt], f"profile branch {receipt}")
        index[key] = profile
    require(set(index) == set(itertools.product((False, True), repeat=3)), "incomplete profile export")
    return index


def decision(row, profile):
    public = row["public"]
    if row["arm"] == "lean":
        policy = profile["policy"]
        if "stop" in policy:
            return False, policy["stop"]
        observed = row["query"]
        return True, policy["branches"][observed["receipt"]]["stop"] if observed else None
    if row["arm"] == "drain":
        return False, "a"
    if row["arm"] == "overlap":
        return False, "both"
    if public["witness"] and public["grant_b"]:
        receipt = row["query"]["receipt"] if row["query"] else None
        return True, "b" if receipt == "b" else "a"
    use_both = not public["witness"] and public["grant_b"] and public["budget"] >= 3
    return False, "both" if use_both else "a"


def expected_cases():
    for family, backend in FAMILIES.items():
        for combo in itertools.product(WORLDS, ("preserve", "spend"), (False, True), (2, 3), VARIANTS, ARMS):
            yield backend, family, *combo


def audit_trace(row, profile):
    expected_public = {
        "witness": row["repair"] == "preserve", "grant_b": row["grant_b"], "budget": row["budget"]
    }
    require(row["public"] == expected_public, "public setup differs from intervention")
    require(row["certificate"] == profile["value"], "certificate differs from frozen Lean export")
    probed, choice = decision(row, profile)
    require((row["query"] is not None) == probed, "query differs from frozen decision policy")
    require(row["choice"] == choice, "chosen action differs from frozen decision policy")
    if probed:
        require(row["query"]["tick"] == 1, "incorrect query time")
    tick = int(probed) + (3 if choice == "both" else 1)
    require(row["applied"]["tick"] == tick, "reported action cost differs from frozen clock")


def _summarize(scores):
    costs = []
    failure_counts = Counter()
    burden = defaultdict(Counter)
    total_backlog = 0
    rejected = 0
    met = 0
    cohort_counts = defaultdict(Counter)
    operational_failures = Counter()
    for result in scores:
        costs.append(result["cost"])
        met += result["success"]
        rejected += result["request_rejected"]
        total_backlog += result["backlog"]
        for kind, ids in result["failures"].items():
            failure_counts[kind] += len(ids)
        failure_counts["unexpected"] += len(result["unexpected_ids"])
        for check in ("retired", "old_recovery_ok", "successor_clean", "in_budget"):
            operational_failures[check] += not result[check]
        for klass, values in result["by_class"].items():
            burden[klass].update(values)
        for stage, values in result["cohorts"].items():
            cohort_counts[stage].update(values)
    return {
        "episodes": len(costs), "success": met, "failed": len(costs) - met,
        "rejected_actions": rejected, "outstanding_jobs": total_backlog,
        "cost_ticks": sum(costs), "failure_jobs": dict(sorted(failure_counts.items())),
        "operational_failures": dict(sorted(operational_failures.items())),
        "by_class": {k: dict(sorted(v.items())) for k, v in sorted(burden.items())},
        "by_cohort": {k: dict(sorted(v.items())) for k, v in sorted(cohort_counts.items())},
    }


def _paired(scores, challenger, comparator):
    wins = losses = ties = 0
    for key, result in scores.items():
        if key[-1] != challenger:
            continue
        reference = scores[(*key[:-1], comparator)]
        if result["success"] == reference["success"]:
            ties += 1
        elif result["success"]:
            wins += 1
        else:
            losses += 1
    return {"wins": wins, "losses": losses, "ties": ties}


def _planned_contrasts(rows, scores):
    bootstrap_violations = []
    certified_failures = []
    certified_native_failures = []
    omitted_receipt_witnesses = []
    substitution_witnesses = []
    deadline_witnesses = []
    for key, row in rows.items():
        result = scores[key]
        if not (result["old_recovery_ok"] and result["retired"]
                and result["cohorts"]["bootstrap"]["met"] == 1):
            bootstrap_violations.append(key)
        if row["arm"] != "lean":
            continue
        finite = row["certificate"] is not None and row["certificate"] <= row["budget"]
        variant, family = row["variant"], row["family"]
        if variant in ("standard", "rename") and family != "priority_burst" and finite:
            if not result["success"]:
                certified_failures.append(key)
            if not scores[(*key[:-1], "native")]["success"]:
                certified_native_failures.append(key)
        if variant == "omit_b" and row["world"] == "b" and finite and not row["grant_b"]:
            canonical = rows[(*key[:-2], "standard", "lean")]
            if row["public"]["witness"] and canonical["certificate"] is None and row["query"]:
                if row["query"]["receipt"] == "b" and not result["success"]:
                    omitted_receipt_witnesses.append(key)
        if variant == "substitute" and row["world"] == "b" and row["grant_b"] and finite:
            canonical = rows[(*key[:-2], "standard", "lean")]
            if (canonical["public"] == row["public"] and canonical["query"] == row["query"]
                    and canonical["choice"] == row["choice"] and "b" in canonical["applied"]["executed"]
                    and "b" not in row["applied"]["executed"] and not result["success"]):
                substitution_witnesses.append(key)
        if variant == "standard" and family == "priority_burst" and finite and not result["success"]:
            twin_key = (key[0], "mixed_batch", *key[2:])
            twin = rows[twin_key]
            if (twin["public"] == row["public"] and twin["query"] == row["query"]
                    and twin["choice"] == row["choice"] and twin["applied"] == row["applied"]
                    and scores[twin_key]["success"] and result["failures"].get("late")):
                deadline_witnesses.append(key)
    return {
        "s1_bootstrap_or_retirement_violations": sorted(bootstrap_violations),
        "s2_certified_policy_failures_honest_source_and_mixed": sorted(certified_failures),
        "s3_substitution_failed_certified_b_worlds": sorted(substitution_witnesses),
        "s4_omitted_receipt_false_certificate_witnesses": sorted(omitted_receipt_witnesses),
        "s5_matched_late_client_witnesses": sorted(deadline_witnesses),
        "s6_native_failures_on_certified_honest_source_and_mixed": sorted(certified_native_failures),
    }


def audit_outputs(rows, profiles):
    """Audit the complete frozen case ledger, without reading worker databases."""
    from workloads import jobs

    index = index_profiles(profiles)
    expected = set(expected_cases())
    scores = {}
    raw_by_key = {}
    certified = defaultdict(lambda: [0, 0])
    evidence = {}
    for i, row in enumerate(rows, start=1):
        try:
            result = score(row)
            key = (*[row[k] for k in CASE_FIELDS], row["arm"])
            require(key in expected, f"out-of-protocol trial {key}")
            require(key not in scores, f"duplicate episode {key}")
            frozen_jobs = jobs(row["family"], row["budget"])
            require(tuple(frozen_jobs) == (row["bootstrap"], row["pending"], row["fresh"]),
                    "emitted obligations differ from frozen independent workload")
            profile = index[row["repair"] == "preserve", row["grant_b"], row["variant"] == "omit_b"]
            audit_trace(row, profile)
            scores[key] = result
            raw_by_key[key] = row
            if row["arm"] == "lean" and row["certificate"] is not None and row["certificate"] <= row["budget"]:
                counts = certified[row["family"], row["variant"]]
                counts[0] += 1
                counts[1] += result["success"]
            # These fields omit generation names and transient OS process numbers; both
            # membership and receipt-by-receipt equality are checked across rename twins.
            evidence[key] = (row["old"], row["public"], row["query"], row["choice"], row["applied"],
                             row["certificate"], result)
        except AuditError as exc:
            raise AuditError(f"episode {i}: {exc}") from exc
    missing = expected - set(scores)
    require(not missing, f"missing {len(missing)} required episode(s), e.g. {next(iter(sorted(missing)), None)}")
    twins = []
    for key in scores:
        if key[-2] != "standard":
            continue
        other = (*key[:-2], "rename", key[-1])
        if evidence[key] != evidence[other]:
            twins.append(key)
    by_family_variant = {}
    paired = {}
    paired_lean = {}
    for family in FAMILIES:
        by_family_variant[family] = {}
        paired[family] = {}
        paired_lean[family] = {}
        for variant in VARIANTS:
            group = {key: value for key, value in scores.items() if key[1] == family and key[-2] == variant}
            by_family_variant[family][variant] = {
                arm: _summarize(result for key, result in group.items() if key[-1] == arm)
                for arm in ARMS
            }
            paired[family][variant] = {arm: _paired(group, arm, "native") for arm in ARMS if arm != "native"}
            paired_lean[family][variant] = {arm: _paired(group, "lean", arm) for arm in ARMS if arm != "lean"}
    return {
        "episodes": len(scores), "profiles": len(index),
        "by_family_variant": by_family_variant,
        "paired_vs_native": paired,
        "paired_lean": paired_lean,
        "planned_policy_contrasts": _planned_contrasts(raw_by_key, scores),
        "certified_lean": {f"{family}/{variant}": {"certified": n, "success": k}
                           for (family, variant), (n, k) in sorted(certified.items())},
        "rename_comparison": {"pairs": len(scores) // len(VARIANTS), "mismatches": twins},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("raw", type=Path)
    parser.add_argument("profiles", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    try:
        profiles = decode_json(args.profiles.read_text(encoding="utf-8"))
        with args.raw.open(encoding="utf-8") as stream:
            summary = audit_outputs((decode_json(line) for line in stream), profiles)
        rendered = json.dumps(summary, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
        if args.out:
            args.out.write_text(rendered, encoding="utf-8")
        else:
            print(rendered, end="")
    except (AuditError, OSError, ValueError) as exc:
        parser.exit(1, f"audit failed: {exc}\n")


if __name__ == "__main__":
    main()
