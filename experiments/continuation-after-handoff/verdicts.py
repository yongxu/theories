"""AI-written. Apply the six prospective decisions to complete, audited trial grids."""

import argparse
import json
from collections import Counter, namedtuple
from pathlib import Path

import check_paths
import verify


Key = namedtuple("Key", (*verify.CASE_FIELDS, "arm"))
Stratum = namedtuple("Stratum", check_paths.STRATUM_FIELDS)
HONEST = {"standard", "rename"}
ORDINARY = {"fifo_pair", "mixed_batch"}


def key_of(row):
    return Key(*(row[field] for field in Key._fields))


def stratum_key(row):
    return Stratum(*(row[field] for field in Stratum._fields))


def episode_key(group, world, arm):
    return Key(**group._asdict(), world=world, arm=arm)


def verdict(condition):
    return "SUPPORTED" if condition else "DEFEATED"


def within_budget(row):
    return row["certificate"] is not None and row["certificate"] <= row["budget"]


def relax_one_deadline(row):
    """Rescore the identical urgent ledger under a one-field counterfactual."""
    tight = [job for job in row["pending"] if job["due"] < row["budget"]]
    verify.require(len(tight) == 1, "expected one early deadline among the accepted obligations")
    job = tight[0]
    pending = [({**item, "due": row["budget"]} if item["id"] == job["id"] else item)
               for item in row["pending"]]
    rescored = verify.score({**row, "pending": pending})
    return {"job_id": job["id"], "original_due": job["due"], "counterfactual_due": row["budget"],
            "rescored_success": rescored["success"], "rescored_failures": rescored["failures"]}


def same_action_trace(left, right):
    return all(left[name] == right[name] for name in ("public", "query", "choice", "applied"))


def trace(row, result):
    """Keep enough raw client evidence for a reader to check the selected witness."""
    return {
        **key_of(row)._asdict(),
        "public": row["public"], "certificate": row["certificate"],
        "query": row["query"], "choice": row["choice"], "applied": row["applied"],
        "old_pid": row["old_pid"], "new_pid": row["new_pid"], "old": row["old"],
        "retired_before_new": row["retired_before_new"],
        "jobs": [row["bootstrap"], *row["pending"], *row["fresh"]], "effects": row["effects"],
        "success": result["success"], "failures": result["failures"],
    }


def repair_decision(rows_with_scores):
    failures = []
    count = 0
    for key, row, result in rows_with_scores:
        count += 1
        if not (result["old_recovery_ok"] and result["retired"] and result["successor_clean"]
                and result["cohorts"]["bootstrap"] == {"issued": 1, "met": 1}
                and row["public"]["witness"] == (key.repair == "preserve")):
            failures.append(key._asdict())
    return {"verdict": verdict(count and not failures), "episodes_checked": count, "failures": failures}


def sufficiency_decision(strata, scores):
    failed = []
    intervention = []
    checked = certified_worlds = 0
    for group, observed in strata.items():
        if group.family not in ORDINARY or group.variant not in HONEST:
            continue
        checked += 1
        expected = (2 if group.repair == "preserve" else 3) if group.grant_b else None
        admitted = observed["certificate_within_budget"]
        robust = observed["best_client_worst_tick"] is not None
        physical_bound = expected if expected is not None and expected <= group.budget else None
        selected = [scores[episode_key(group, w, "lean")]["success"] for w in verify.WORLDS]
        certified_worlds += len(selected) if admitted else 0
        if not (observed["model_value"] == expected == observed["physical_reference_before_budget"]
                and admitted == robust and observed["best_client_worst_tick"] == physical_bound
                and (not admitted or (all(selected) and
                                      observed["selected_client_worst_tick"] == expected))):
            failed.append(group._asdict())
        if group.repair == "preserve" and group.grant_b and group.budget == 2:
            other = strata[group._replace(repair="spend")]
            intervention.append(robust and other["best_client_worst_tick"] is None)
    return {"verdict": verdict(checked and intervention and all(intervention) and not failed),
            "strata_checked": checked, "certified_worlds_checked": certified_worlds,
            "preserve_beats_spend_at_two": sum(intervention),
            "repair_pairs": len(intervention), "failed_strata": failed}


def intervention_decision(rows, scores, paths, policy_audit):
    """All affordable, permitted B paths must expose substitution, even if no policy takes them."""
    examined = mismatches = 0
    for key, ordinary in paths.items():
        if key.variant != "standard" or not key.grant_b or ordinary["applied"]["tick"] > key.budget:
            continue
        if ordinary["choice"] not in ("b", "both"):
            continue
        examined += 1
        denied = paths[key._replace(grant_b=False)]
        sub = paths[key._replace(variant="substitute")]
        # Inspect actual delivery to the end client in B, including physically delivered but late jobs.
        standard_ids = {e["id"] for e in ordinary["effects"]}
        sub_ids = {e["id"] for e in sub["effects"]}
        pending_ids = {j["id"] for j in ordinary["pending"] + ordinary["fresh"]}
        known_change = ordinary["public"]["grant_b"] and not denied["public"]["grant_b"]
        hidden_change = sub["public"] == ordinary["public"] and sub["choice"] == ordinary["choice"]
        route_evidence = ("b" in ordinary["applied"]["executed"]
                          and denied["applied"]["executed"] == [] and sub["applied"]["executed"] == ["a"])
        if not (known_change and hidden_change and route_evidence
                and (key.world != "b" or (pending_ids <= standard_ids and not pending_ids & sub_ids))):
            mismatches += 1
    sub_failures = [k for k, row in rows.items() if k.arm == "lean" and k.variant == "substitute"
                    and k.world == "b" and k.grant_b and within_budget(row)
                    and scores[k]["failures"] and scores[k]["backlog"] > 0]
    twins = policy_audit["rename_comparison"]
    paths_matched = [same_action_trace(row, paths[key._replace(variant="rename")])
                     for key, row in paths.items() if key.variant == "standard"]
    return {"verdict": verdict(not twins["mismatches"] and paths_matched and all(paths_matched)
                               and examined and not mismatches and sub_failures),
            "rename_policy_pairs": twins["pairs"], "rename_policy_mismatches": twins["mismatches"],
            "rename_path_pairs": len(paths_matched), "rename_path_mismatches": paths_matched.count(False),
            "affordable_permitted_B_paths": examined, "route_comparison_mismatches": mismatches,
            "certified_B_failures": len(sub_failures)}


def omitted_decision(rows, scores, strata):
    candidates = []
    scope = [key for key in sorted(rows) if key.variant == "omit_b" and key.arm == "lean"
             and key.repair == "preserve" and not key.grant_b and key.world == "b"]
    for key in scope:
        row, result = rows[key], scores[key]
        ordinary = rows[key._replace(variant="standard")]
        observed = strata[stratum_key(row)]
        if (within_budget(row) and ordinary["certificate"] is None and row["query"]
                and row["query"]["receipt"] == "b" and result["failures"] and not result["success"]
                and observed["best_client_worst_tick"] is None and observed["reasons"].get("unpriced_receipt", 0)):
            candidates.append(key)
    selected = candidates[0] if candidates else None
    return {"verdict": verdict(candidates), "eligible_pairs": len(scope), "witness_pairs": len(candidates),
            "first_lexicographic_pair": None if selected is None else {
                variant: trace(rows[selected._replace(variant=variant)], scores[selected._replace(variant=variant)])
                for variant in ("standard", "omit_b")}}


def deadline_decision(rows, scores, strata):
    # Prefer the honest certified standard Lean contrast as the published witness.
    # Within that set choose the first tuple in frozen Key field order.
    matches = []
    examples = []
    urgent_failures = 0
    for key in sorted(rows):
        if key.family != "mixed_batch":
            continue
        peer = key._replace(family="priority_burst")
        m, u = rows[key], rows[peer]
        ms, us = scores[key], scores[peer]
        if key.arm == "lean" and key.variant in HONEST and within_budget(u) and not us["success"]:
            urgent_failures += 1
        if not same_action_trace(m, u) or ms["success"] == us["success"]:
            continue
        matches.append(key)
        if (key.variant == "standard" and key.arm == "lean" and within_budget(u)
                and ms["success"] and not us["success"] and us["backlog"] == 0
                and set(us["failures"]) == {"late"}
                and any(job["id"] in us["failures"]["late"] and job["due"] < key.budget
                        for job in u["pending"])):
            contrast = relax_one_deadline(u)
            if contrast["rescored_success"]:
                examples.append((key, peer, contrast))
    urgent = [entry for g, entry in strata.items() if g.family == "priority_burst"]
    robust_urgent = sum(entry["best_client_worst_tick"] is not None for entry in urgent)
    first = examples[0] if examples else None
    return {
        "three_fields_suffice": verdict(not matches), "matched_different_outcomes": len(matches),
        "client_deadline_rival": verdict(examples and urgent_failures and urgent and robust_urgent == 0),
        "certified_urgent_failures_honest": urgent_failures, "urgent_strata": len(urgent),
        "urgent_strata_with_a_common_successful_plan": robust_urgent,
        "first_lexicographic_deadline_pair": None if first is None else {
            first[0].family: trace(rows[first[0]], scores[first[0]]),
            first[1].family: trace(rows[first[1]], scores[first[1]]),
            "identical_urgent_ledger_one_deadline_changed": first[2]},
    }


def compare(first, second):
    if first == second:
        return "ties"
    return "wins" if first else "losses"


def comparison_decision(rows, scores, strata):
    by_family = {}
    for family in sorted(verify.FAMILIES):
        family_groups = [g for g in strata if g.family == family]
        keys = [k for k in scores if k.family == family and k.arm == "lean"]
        comparisons = {}
        for arm in ("native", "drain", "overlap"):
            count = Counter(compare(scores[k]["success"], scores[k._replace(arm=arm)]["success"])
                            for k in keys)
            comparisons[arm] = {v: count[v] for v in ("wins", "losses", "ties")}
        policy_rates = {}
        for arm in verify.ARMS:
            joint = sum(all(scores[episode_key(g, w, arm)]["success"] for w in verify.WORLDS)
                        for g in family_groups)
            episodes = sum(scores[k._replace(arm=arm)]["success"] for k in keys)
            receipt_counts = Counter(rows[k._replace(arm=arm)]["query"]["receipt"]
                                     for k in keys if rows[k._replace(arm=arm)]["query"] is not None)
            policy_rates[arm] = {"successful_episodes": episodes, "episodes": len(keys),
                                 "jointly_successful_strata": joint, "strata": len(family_groups),
                                 "inspection_receipts_at_tick_one": dict(sorted(receipt_counts.items()))}
        honest = [g for g in family_groups if g.variant in HONEST]
        honest_robust = [g for g in honest if strata[g]["best_client_worst_tick"] is not None]
        native_misses = [g for g in honest_robust
                         if not all(scores[episode_key(g, w, "native")]["success"] for w in verify.WORLDS)]
        by_family[family] = {"lean_paired_against": comparisons, "objectives": policy_rates,
                             "honest_feasible_strata": len(honest_robust),
                             "native_misses_on_honest_feasible_strata": [g._asdict() for g in native_misses],
                             "honest_strata": len(honest),
                             "achievable_joint_strata": sum(strata[g]["best_client_worst_tick"] is not None
                                                           for g in family_groups)}
    admitted = [k for k, row in rows.items() if k.family in ORDINARY and k.variant in HONEST
                and k.arm == "lean" and within_budget(row)]
    native_misses = sum(not scores[k._replace(arm="native")]["success"] for k in admitted)
    native_mismatch = sum(
        all(scores[episode_key(g, w, "native")]["success"] for w in verify.WORLDS)
        != (s["best_client_worst_tick"] is not None) for g, s in strata.items())
    return {"native_on_certified_ordinary": verdict(admitted and not native_misses),
            "episodes_checked": len(admitted), "native_failures": native_misses,
            "native_vs_achievable_joint_set_mismatches": native_mismatch,
            "unique_control_advantage": "WITHDRAWN_ON_THIS_GRID" if native_mismatch == 0 else "UNESTABLISHED",
            "by_family": by_family}


def evaluate(policy_rows, path_rows, profiles):
    policy_audit = verify.audit_outputs(policy_rows, profiles)
    path_audit = check_paths.audit_paths(path_rows, profiles)
    rows = {key_of(row): row for row in policy_rows}
    paths = {key_of(row): row for row in path_rows}
    scores = {k: verify.score(row) for k, row in rows.items()}
    strata = {stratum_key(s): s for s in path_audit["strata"]}
    path_scores = {k: verify.score(row, allowed_arms=check_paths.SEQUENCES) for k, row in paths.items()}
    # The policy and its forced replay must dispatch and deliver the same way in this
    # deterministic design. Detect instrumentation/ledger inconsistency before inference.
    for k, row in rows.items():
        forced = k._replace(arm=("inspect-" if row["query"] is not None else "direct-") + row["choice"])
        verify.require(same_action_trace(row, paths[forced]) and scores[k] == path_scores[forced],
                       f"forced path and policy disagree for {k}")
    repairs = [(k, row, scores[k]) for k, row in rows.items()]
    repairs.extend((k, row, path_scores[k]) for k, row in paths.items())
    return {"policy_episodes": len(rows), "physical_episodes": len(paths), "robust_strata": len(strata),
            "S1": repair_decision(repairs), "S2": sufficiency_decision(strata, scores),
            "S3": intervention_decision(rows, scores, paths, policy_audit),
            "S4": omitted_decision(rows, scores, strata), "S5": deadline_decision(rows, scores, strata),
            "S6": comparison_decision(rows, scores, strata),
            "all_policy_arms_by_family_and_variant": policy_audit["by_family_variant"]}


def read_rows(path):
    with path.open(encoding="utf-8") as stream:
        return [verify.decode_json(line) for line in stream]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("policy", type=Path)
    parser.add_argument("paths", type=Path)
    parser.add_argument("profiles", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    try:
        reports = evaluate(read_rows(args.policy), read_rows(args.paths),
                           verify.decode_json(args.profiles.read_text(encoding="utf-8")))
        args.out.write_text(json.dumps(reports, ensure_ascii=False, allow_nan=False, indent=2) + "\n",
                            encoding="utf-8")
    except (verify.AuditError, OSError, TypeError, KeyError, ValueError) as err:
        parser.exit(1, f"invalid or incomplete trial evidence: {err}\n")


if __name__ == "__main__":
    main()
