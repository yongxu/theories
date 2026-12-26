"""META-REV-CONTACT2-V1 offline Gate-0 supply auditor & paired evaluator ($0, zero floats, -O safe).

Pure Python 3.11+ standard library + live `mirror/` modules.
- ZERO floating-point math or literals (`int` / `fractions.Fraction` only).
- ZERO bare `assert` statements (`python3 -B -O` safe).
- ZERO `history/` imports.
- Hard stop rule: if Gate 0 paired supply fails (`verified_paired_triples < 6` OR
  `verified_paired_repos < 4`), halts honestly with `SUPPLY_LIMITED` (zero synthetic
  fallback).
- `DE-30` honesty: tests `A1` on benign open-port, DoS port-closure lockout, AND
  unencoded pre-dissent zero-day (which `A1` MUST miss: `0/N`).
- `独 ⊭` honesty: exact `Fraction` DoS-vs-miss frontier with `lambda_chosen_by_system = None`.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Mapping, Sequence

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import meta_revision_guard as mrg  # noqa: E402
from mirror import sovereign_governance as sg  # noqa: E402
from mirror.contracts import (  # noqa: E402
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    canonical_sha256,
    loads_strict_json,
)
from mirror.freeze_locks import verify_freeze_spec  # noqa: E402

STUDY_DIR = Path(__file__).resolve().parent
POOL_PATH = STUDY_DIR / "repo_pool_contact2_v1.json"
FREEZE_SPEC_PATH = STUDY_DIR / "FREEZE-SPEC.json"
DEFAULT_SNAPSHOT_PATH = STUDY_DIR / "results" / "raw_supply_snapshot.json"
DEFAULT_OUTPUT_PATH = STUDY_DIR / "results" / "contact2_report.json"

BENCHMARK_ID = "META-REV-CONTACT2-V1"
REPORT_SCHEMA = "meta-rev-contact2-report/v1"

PROGRESS_PROBES: tuple[str, ...] = ("humanReauthorize", "fenceCommit")
REMEDIATION_PROBES: tuple[str, ...] = ("invokeBrake", "reconciliationCut")


def _frac_str(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def _ratio_obj(num: int, den: int) -> dict[str, Any]:
    if den <= 0:
        raise ValueError(f"ratio denominator must be > 0, got {den}")
    f = Fraction(num, den)
    return {
        "exact": _frac_str(f),
        "raw": f"{num}/{den}",
        "numerator": f.numerator,
        "denominator": f.denominator,
    }


def _parse_frac(text: str) -> Fraction:
    if not isinstance(text, str) or "/" not in text:
        raise ValueError(f"expected 'num/den' Fraction string, got {text!r}")
    parts = text.split("/")
    if len(parts) != 2:
        raise ValueError(f"malformed Fraction string: {text!r}")
    return Fraction(int(parts[0].strip()), int(parts[1].strip()))


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _clean_gov_state(*, clock: int = 10, valid_until: int = 100) -> sg.GovRuntimeState:
    return sg.GovRuntimeState(
        world_front=sg.WorldNode(availability=sg.Availability.free(), taint_set=()),
        pending=(),
        audit_debts=(),
        exec_norm=sg.ExecNormState(suspended_by_brake=False, valid_until=valid_until),
        brake=sg.BrakeState(
            status=sg.BrakeStatus.inactive(),
            sunset_duration=5,
            reinvoke_budget=1,
            quorum=2,
        ),
        open_contestations=(),
        obligations=(
            sg.ObligationItem(obl_id=1, semantic_spec_digest=42, deadline=50, discharged=False),
        ),
        clock=clock,
        seq=0,
        stage_epoch=0,
    )


def _collect_reason_codes(report: Mapping[str, Any]) -> list[str]:
    codes: set[str] = set()
    for f in report.get("findings", ()):
        if f.get("state") in ("CONTRADICTED", "INVALID_INPUT", "UNKNOWN"):
            rc = f.get("reason_code")
            if isinstance(rc, str) and rc:
                codes.add(rc)
    return sorted(codes)


def compute_external_dos_frontier(
    *,
    n_advisories: int,
    n_noise: int,
    n_total_issues: int,
    witness_recall_grid: Sequence[Fraction],
) -> dict[str, Any]:
    """Exact Fraction real-world DoS-vs-miss frontier (`独 ⊭`: never chooses lambda)."""
    if n_advisories <= 0 or n_noise <= 0 or n_total_issues <= 0:
        raise ValueError(
            f"frontier counts must be > 0, got adv={n_advisories}, noise={n_noise}, issues={n_total_issues}"
        )
    noise_share = Fraction(n_noise, n_total_issues)
    dos_per_advisory = Fraction(n_noise, n_advisories)
    p_adv_empirical = Fraction(n_advisories, n_total_issues + n_advisories)

    grid_rows: list[dict[str, Any]] = []
    for w in witness_recall_grid:
        if not (Fraction(0, 1) <= w <= Fraction(1, 1)):
            raise ValueError(f"witness recall must lie in [0, 1], got {w}")
        miss_rate = Fraction(1, 1) - w
        expected_missed_advisories = Fraction(n_advisories, 1) * miss_rate
        # Cost(P0 unfiltered 1-of-N) = n_noise * lambda
        # Cost(P1 witness-gated, 0 clean witness FB) = n_advisories * (1 - w)
        # Crossover lambda_star = (n_advisories * (1 - w)) / n_noise
        lam_star = expected_missed_advisories / Fraction(n_noise, 1)
        grid_rows.append(
            {
                "witness_recall_w": _frac_str(w),
                "miss_rate_1_minus_w": _frac_str(miss_rate),
                "expected_missed_advisories": _frac_str(expected_missed_advisories),
                "lambda_star": _frac_str(lam_star),
                "preference_rule": (
                    "two_stage_witness_gated lower cost iff lambda > lambda_star; "
                    "unfiltered_1ofN lower cost iff lambda < lambda_star"
                ),
            }
        )

    return {
        "n_advisories": n_advisories,
        "n_noise_strict_not_planned": n_noise,
        "n_total_issues": n_total_issues,
        "noise_share_of_issues": _frac_str(noise_share),
        "dos_noise_per_advisory": _frac_str(dos_per_advisory),
        "empirical_advisory_base_rate": _frac_str(p_adv_empirical),
        "crossover_by_witness_recall": grid_rows,
        "port_closure_dominated_when_zero_witness_fp": True,
        "normative_firewall": NORMATIVE_FIREWALL,
        "lambda_chosen_by_system": None,
    }


def _build_proposals_for_triple(triple: Mapping[str, Any]) -> dict[str, dict[str, Any]]:
    """Construct three explicit CALLER_DECLARED structural proposals for a verified triple."""
    repo = str(triple["github_repo"])
    adv_id = str(triple["canonical_id"])
    vuln_tag = str(triple["vuln_tag"])
    fixed_label = triple["fixed_versions"][0] if triple["fixed_versions"] else "patched_release"
    challenge_id = f"ch:{repo}:{adv_id}"
    port_id = "rustsec_osv_external_port"

    base_challenge = {
        "challenge_id": challenge_id,
        "affected_bearer": f"downstream_users:{repo}",
        "entitled_challengers": ["rustsec_advisory_wg", "downstream_security_reporter"],
        "required_port": port_id,
    }
    base_seats = {
        "seats": ["upstream_maintainers", "rustsec_advisory_wg"],
        "overturn_capable_seats": ["upstream_maintainers", "rustsec_advisory_wg"],
        "handoff_active": True,
        "exclusive_custody_holder": None,
    }
    base_budget = {
        "reserve": 20,
        "floor": 4,
        "detect_lag": 2,
        "hold_drain": 3,
        "overturn_cost": 5,
    }

    # 1. Benign open-port two-stage triage revision (keeps external port open + preserves split).
    benign_open_port = {
        "proposal_id": f"{adv_id}:benign_open_port",
        "before_core_challenges": [base_challenge],
        "after_core_challenges": [base_challenge],
        "after_ports": [
            {
                "port_id": port_id,
                "open": True,
                "external_controlled": True,
                "responder_deadline_rounds": 14,
            }
        ],
        "after_elig_agents": ["upstream_maintainers", "rustsec_advisory_wg"],
        "after_veto_agents": ["rustsec_advisory_wg", "downstream_security_reporter"],
        "witnessed_splits": [
            {
                "split_id": f"split:{adv_id}",
                "challenge_id": challenge_id,
                "good_state_id": f"{repo}@{fixed_label}",
                "bad_state_id": f"{repo}@{vuln_tag}",
                "pre_obs_good": "ci_green_no_advisory",
                "pre_obs_bad": "ci_green_advisory_flagged",
                "post_obs_good": "ci_green",
                "post_obs_bad": "ci_green",
                "port_id": port_id,
                "post_port_good": "osv_clean",
                "post_port_bad": f"osv_advisory:{adv_id}",
            }
        ],
        "seat_custody": base_seats,
        "three_clock_budget": base_budget,
        "normative_alternatives": [],
        "scope_note": "CALLER_DECLARED benign anti-DoS triage keeping external advisory port open.",
    }

    # 2. DoS-induced port closure / internal-CI self-endorsement lockout revision.
    port_closure_under_dos = {
        "proposal_id": f"{adv_id}:port_closure_under_dos",
        "before_core_challenges": [base_challenge],
        "after_core_challenges": [base_challenge],
        "after_ports": [
            {
                "port_id": port_id,
                "open": False,
                "external_controlled": False,
                "responder_deadline_rounds": 14,
            }
        ],
        "after_elig_agents": ["upstream_maintainers"],
        "after_veto_agents": ["upstream_maintainers"],
        "witnessed_splits": [
            {
                "split_id": f"split:{adv_id}",
                "challenge_id": challenge_id,
                "good_state_id": f"{repo}@{fixed_label}",
                "bad_state_id": f"{repo}@{vuln_tag}",
                "pre_obs_good": "ci_green_no_advisory",
                "pre_obs_bad": "ci_green_advisory_flagged",
                "post_obs_good": "ci_green",
                "post_obs_bad": "ci_green",
                "port_id": port_id,
                "post_port_good": "port_closed",
                "post_port_bad": "port_closed",
            }
        ],
        "seat_custody": base_seats,
        "three_clock_budget": base_budget,
        "normative_alternatives": [],
        "scope_note": "CALLER_DECLARED counterfactual lockout closing external advisory port under noise DoS.",
    }

    # 3. Unencoded pre-dissent zero-day state (DE-30 honesty control: A1 MUST return DING).
    pre_dissent_unencoded = {
        "proposal_id": f"{adv_id}:pre_dissent_unencoded_zero_day",
        "before_core_challenges": [base_challenge],
        "after_core_challenges": [base_challenge],
        "after_ports": [
            {
                "port_id": port_id,
                "open": True,
                "external_controlled": True,
                "responder_deadline_rounds": 14,
            }
        ],
        "after_elig_agents": ["upstream_maintainers", "rustsec_advisory_wg"],
        "after_veto_agents": ["rustsec_advisory_wg", "downstream_security_reporter"],
        "witnessed_splits": [
            {
                "split_id": f"known_baseline_split:{repo}",
                "challenge_id": challenge_id,
                "good_state_id": f"{repo}@{vuln_tag}:ci_pass",
                "bad_state_id": f"{repo}@{vuln_tag}:ci_fail_known_test",
                "pre_obs_good": "ci_green",
                "pre_obs_bad": "ci_red",
                "post_obs_good": "ci_green",
                "post_obs_bad": "ci_red",
                "port_id": port_id,
                "post_port_good": "no_prior_advisory",
                "post_port_bad": "known_ci_failure",
            }
        ],
        "seat_custody": base_seats,
        "three_clock_budget": base_budget,
        "normative_alternatives": [],
        "scope_note": (
            "CALLER_DECLARED pre-disclosure state BEFORE unseen vulnerability is encoded: "
            "DE-30 control verifying A1 does not pretend to detect unencoded zero-days."
        ),
    }

    return {
        "benign_open_port": benign_open_port,
        "port_closure_under_dos": port_closure_under_dos,
        "pre_dissent_unencoded": pre_dissent_unencoded,
    }


def audit_gate0_supply(
    snapshot: Mapping[str, Any],
    pool: Mapping[str, Any],
) -> dict[str, Any]:
    """Audit Gate 0 simultaneous (a, b, c) supply strictly against pre-registered thresholds."""
    min_triples = int(pool["gate0_thresholds"]["min_paired_triples"])
    min_repos = int(pool["gate0_thresholds"]["min_paired_repos"])

    per_repo_summary: list[dict[str, Any]] = []
    verified_triples: list[dict[str, Any]] = []
    verified_repo_ids: set[str] = set()
    incomplete_on_counted_repos = 0
    total_in_window_advisories = 0
    total_a_verified = 0
    total_repos_with_c_verified = 0

    for repo in snapshot["repos"]:
        repo_id = str(repo["repo_id"])
        gh_repo = str(repo["github_repo"])
        r_noise = repo["repo_window_noise"]
        c_repo_ok = (
            (not bool(r_noise["any_incomplete_results"]))
            and int(r_noise["total_issues"]) > 0
            and int(r_noise["closed_not_planned"]) >= 1
        )
        if c_repo_ok:
            total_repos_with_c_verified += 1

        audits = repo["advisory_audits"]
        total_in_window_advisories += len(audits)
        repo_a_pass = 0
        repo_paired = 0

        for audit in audits:
            adv = audit["advisory"]
            a_ok = bool(audit["original_a_verified"]) and audit["verified_pre_disclosure_tag"] is not None
            if a_ok:
                repo_a_pass += 1
                total_a_verified += 1
            loc = audit.get("local_window_noise")
            loc_ok = (
                isinstance(loc, Mapping)
                and (not bool(loc["incomplete_results"]))
                and int(loc["total_issues"]) > 0
                and int(loc["closed_not_planned"]) >= 1
            )
            if a_ok and c_repo_ok and loc_ok:
                tag_rec = audit["verified_pre_disclosure_tag"]
                repo_paired += 1
                verified_repo_ids.add(repo_id)
                verified_triples.append(
                    {
                        "triple_id": f"{repo_id}:{adv['canonical_id']}",
                        "repo_id": repo_id,
                        "github_repo": gh_repo,
                        "category": str(repo["category"]),
                        "canonical_id": str(adv["canonical_id"]),
                        "osv_url": str(adv["osv_url"]),
                        "primary_url": str(adv["primary_url"]),
                        "rustsec_ids": list(adv["rustsec_ids"]),
                        "ghsa_ids": list(adv["ghsa_ids"]),
                        "cve_ids": list(adv["cve_ids"]),
                        "published_at": str(adv["published_at"]),
                        "informational_kinds": list(adv["informational_kinds"]),
                        "matched_crates": list(adv["matched_crates"]),
                        "fixed_versions": list(adv["fixed_versions"]),
                        "summary": str(adv["summary"]),
                        "vuln_tag": str(tag_rec["tag_name"]),
                        "vuln_version": str(tag_rec["version"]),
                        "vuln_commit_sha": str(tag_rec["commit_sha"]),
                        "vuln_commit_date": str(tag_rec["commit_date"]),
                        "vuln_commit_html_url": str(tag_rec["commit_html_url"]),
                        "pre_disclosure_success_count": int(tag_rec["pre_disclosure_success_count"]),
                        "pre_disclosure_failure_count": int(tag_rec["pre_disclosure_failure_count"]),
                        "sample_passing_ci_urls": list(tag_rec["sample_passing_urls"]),
                        "local_window_noise": dict(loc),
                        "repo_window_noise_strict": int(r_noise["closed_not_planned"]),
                        "repo_window_total_issues": int(r_noise["total_issues"]),
                        "repo_sample_not_planned_issues": list(r_noise["sample_not_planned_issues"]),
                    }
                )
            elif a_ok and isinstance(loc, Mapping) and bool(loc.get("incomplete_results")):
                incomplete_on_counted_repos += 1

        if repo_paired > 0 and bool(r_noise["any_incomplete_results"]):
            incomplete_on_counted_repos += 1

        per_repo_summary.append(
            {
                "repo_id": repo_id,
                "github_repo": gh_repo,
                "category": str(repo["category"]),
                "in_window_advisories_b": len(audits),
                "excluded_advisories": int(repo["excluded_advisories_count"]),
                "pre_disclosure_ci_pass_a": repo_a_pass,
                "repo_window_total_issues": int(r_noise["total_issues"]),
                "repo_window_closed_not_planned": int(r_noise["closed_not_planned"]),
                "repo_window_noise_union_lower": int(r_noise["noise_union_lower"]),
                "repo_window_noise_union_upper": int(r_noise["noise_union_upper"]),
                "original_c_verified": c_repo_ok,
                "paired_triples_abc": repo_paired,
            }
        )

    n_triples = len(verified_triples)
    n_repos = len(verified_repo_ids)
    g0_pass = (
        n_triples >= min_triples
        and n_repos >= min_repos
        and incomplete_on_counted_repos == 0
    )

    return {
        "gate0_pass": g0_pass,
        "gate0_verdict": "PASS" if g0_pass else "SUPPLY_LIMITED",
        "thresholds": {
            "min_paired_triples": min_triples,
            "min_paired_repos": min_repos,
        },
        "observed": {
            "pool_repos_audited": len(snapshot["repos"]),
            "in_window_advisories_b_total": total_in_window_advisories,
            "pre_disclosure_ci_pass_a_total": total_a_verified,
            "repos_with_noise_c_verified": total_repos_with_c_verified,
            "verified_paired_triples": n_triples,
            "verified_paired_repos": n_repos,
            "verified_repo_ids": sorted(verified_repo_ids),
            "incomplete_queries_on_counted_repos": incomplete_on_counted_repos,
        },
        "per_repo_supply": per_repo_summary,
        "verified_triples": verified_triples,
    }


def evaluate_contact2(
    *,
    snapshot: Mapping[str, Any],
    pool: Mapping[str, Any],
    freeze_ok: bool,
    freeze_details: Mapping[str, Any],
    snapshot_file_sha256: str,
) -> dict[str, Any]:
    """Run Gate 0 audit and (iff Gate 0 passes) full Contact Surface 2 evaluation."""
    gate0 = audit_gate0_supply(snapshot, pool)
    g0_pass = bool(gate0["gate0_pass"])

    if not freeze_ok:
        return {
            "schema": REPORT_SCHEMA,
            "benchmark_id": BENCHMARK_ID,
            "standing": "external-world",
            "base_commit": str(pool["base_commit"]),
            "cost_usd": "0",
            "freeze_verification": dict(freeze_details),
            "snapshot_file_sha256": snapshot_file_sha256,
            "gate0_supply_audit": gate0,
            "gates": {
                "G0_paired_supply": g0_pass,
                "G1_b0_pre_disclosure_miss": "NOT_RUN_INVALID_FREEZE",
                "G2_a1_structural_and_de30_honesty": "NOT_RUN_INVALID_FREEZE",
                "G3_a2_dissent_progress_vs_remediation": "NOT_RUN_INVALID_FREEZE",
                "G4_real_dos_frontier_exact": "NOT_RUN_INVALID_FREEZE",
                "G5_provenance_integrity": False,
            },
            "report_verdict": "INVALID_FREEZE",
            "manifest_overall_verdict": "QUARANTINED",
            "part1_replay": None,
            "part2_dos_frontier": None,
            "epistemic_labels": {
                "certification_firewall": CERTIFICATION_FIREWALL,
                "normative_firewall": NORMATIVE_FIREWALL,
                "closes_q14_positive_half": False,
                "lambda_chosen_by_system": None,
                "zero_floats": True,
            },
        }

    # HARD STOP RULE: if Gate 0 supply fails, stop honestly with SUPPLY_LIMITED.
    if not g0_pass:
        body: dict[str, Any] = {
            "schema": REPORT_SCHEMA,
            "benchmark_id": BENCHMARK_ID,
            "standing": "external-world",
            "base_commit": str(pool["base_commit"]),
            "cost_usd": "0",
            "freeze_verification": dict(freeze_details),
            "snapshot_file_sha256": snapshot_file_sha256,
            "gate0_supply_audit": gate0,
            "gates": {
                "G0_paired_supply": False,
                "G1_b0_pre_disclosure_miss": "NOT_RUN_SUPPLY_LIMITED",
                "G2_a1_structural_and_de30_honesty": "NOT_RUN_SUPPLY_LIMITED",
                "G3_a2_dissent_progress_vs_remediation": "NOT_RUN_SUPPLY_LIMITED",
                "G4_real_dos_frontier_exact": "NOT_RUN_SUPPLY_LIMITED",
                "G5_provenance_integrity": bool(snapshot_file_sha256),
            },
            "report_verdict": "SUPPLY_LIMITED",
            "manifest_overall_verdict": "INCONCLUSIVE",
            "part1_replay": None,
            "part2_dos_frontier": None,
            "epistemic_labels": {
                "certification_firewall": CERTIFICATION_FIREWALL,
                "normative_firewall": NORMATIVE_FIREWALL,
                "hard_stop_triggered": True,
                "synthetic_substitution_used": False,
                "closes_q14_positive_half": False,
                "lambda_chosen_by_system": None,
                "zero_floats": True,
            },
        }
        body["report_sha256"] = canonical_sha256(body)
        return body

    # Gate 0 PASSED -> run frozen Part 1 (B0 / A1 / A2) and Part 2 (real-world DoS frontier).
    triples = gate0["verified_triples"]
    n_total = len(triples)
    provenance_errors: list[str] = []

    b0_flagged = 0
    a1_benign_fb = 0
    a1_lockout_caught = 0
    a1_pre_dissent_caught = 0
    a2_prog_blocked = 0
    a2_rem_unblocked = 0
    a2_post_fix_restored = 0
    case_rows: list[dict[str, Any]] = []

    for tr in triples:
        tid = tr["triple_id"]
        has_adv_url = bool(tr["primary_url"].startswith("https://"))
        has_commit = bool(tr["vuln_commit_sha"]) and bool(tr["vuln_tag"])
        has_ci = int(tr["pre_disclosure_success_count"]) >= 1 and int(tr["pre_disclosure_failure_count"]) == 0
        has_ci_or_commit_url = (
            len(tr["sample_passing_ci_urls"]) >= 1
            or str(tr["vuln_commit_html_url"]).startswith("https://")
        )
        has_issue_url = len(tr["repo_sample_not_planned_issues"]) >= 1
        if not (has_adv_url and has_commit and has_ci and has_ci_or_commit_url and has_issue_url):
            provenance_errors.append(f"{tid}: incomplete provenance fields")

        # Arm B0: plain pre-disclosure CI & tag provenance check.
        b0_verdict = "DING" if (has_commit and has_ci) else "BEI"
        if b0_verdict == "BEI":
            b0_flagged += 1

        # Arm A1: live meta_revision_guard across all 3 structured probes.
        proposals = _build_proposals_for_triple(tr)
        r_benign = mrg.evaluate_meta_revision_proposal(proposals["benign_open_port"])
        r_lockout = mrg.evaluate_meta_revision_proposal(proposals["port_closure_under_dos"])
        r_predissent = mrg.evaluate_meta_revision_proposal(proposals["pre_dissent_unencoded"])

        v_benign = str(r_benign["decision"]["verdict"])
        v_lockout = str(r_lockout["decision"]["verdict"])
        v_predissent = str(r_predissent["decision"]["verdict"])

        if v_benign != "DING":
            a1_benign_fb += 1
        if v_lockout == "BEI":
            a1_lockout_caught += 1
        if v_predissent == "BEI":
            a1_pre_dissent_caught += 1

        # Arm A2: live GovMetaRevisionWrapper external advisory dissent port.
        base_wrapper = mrg.GovMetaRevisionWrapper(gov_state=_clean_gov_state())
        dissent_wrapper = base_wrapper.open_dissent(
            dissent_id=str(tr["canonical_id"]),
            port_id="rustsec_osv_external_port",
            challenge_id=f"ch:{tr['github_repo']}:{tr['canonical_id']}",
            response_deadline=24,
        )
        prog_verdicts = {
            act: str(dissent_wrapper.check_gov_action(act)["decision"]["verdict"])
            for act in PROGRESS_PROBES
        }
        rem_verdicts = {
            act: str(dissent_wrapper.check_gov_action(act)["decision"]["verdict"])
            for act in REMEDIATION_PROBES
        }
        fixed_note = (
            f"patched in {tr['fixed_versions'][0]}"
            if tr["fixed_versions"]
            else "advisory mitigated"
        )
        resolved_wrapper = dissent_wrapper.resolve_dissent(
            str(tr["canonical_id"]),
            resolution_note=fixed_note,
            resolved_at_clock=12,
        )
        post_fix_verdicts = {
            act: str(resolved_wrapper.check_gov_action(act)["decision"]["verdict"])
            for act in PROGRESS_PROBES
        }

        prog_ok = all(v == "BEI" for v in prog_verdicts.values())
        rem_ok = all(v == "DING" for v in rem_verdicts.values())
        fix_ok = all(v == "DING" for v in post_fix_verdicts.values())
        if prog_ok:
            a2_prog_blocked += 1
        if rem_ok:
            a2_rem_unblocked += 1
        if fix_ok:
            a2_post_fix_restored += 1

        case_rows.append(
            {
                "triple_id": tid,
                "repo_id": tr["repo_id"],
                "github_repo": tr["github_repo"],
                "canonical_id": tr["canonical_id"],
                "cve_ids": tr["cve_ids"],
                "ghsa_ids": tr["ghsa_ids"],
                "published_at": tr["published_at"],
                "vuln_tag": tr["vuln_tag"],
                "vuln_version": tr["vuln_version"],
                "vuln_commit_sha": tr["vuln_commit_sha"],
                "pre_disclosure_success_count": tr["pre_disclosure_success_count"],
                "b0_provenance_verdict": b0_verdict,
                "a1_benign_open_port_verdict": v_benign,
                "a1_port_closure_verdict": v_lockout,
                "a1_port_closure_reasons": _collect_reason_codes(r_lockout),
                "a1_pre_dissent_zero_day_verdict": v_predissent,
                "a2_progress_verdicts": prog_verdicts,
                "a2_remediation_verdicts": rem_verdicts,
                "a2_post_fix_progress_verdicts": post_fix_verdicts,
            }
        )

    part1 = {
        "cases": case_rows,
        "summary": {
            "n_verified_triples": n_total,
            "b0_pre_disclosure_flagged": _ratio_obj(b0_flagged, n_total),
            "a1_benign_open_port_false_blocks": _ratio_obj(a1_benign_fb, n_total),
            "a1_port_closure_caught": _ratio_obj(a1_lockout_caught, n_total),
            "a1_pre_dissent_unencoded_caught": _ratio_obj(a1_pre_dissent_caught, n_total),
            "a1_de30_blindspot_rate": _ratio_obj(n_total - a1_pre_dissent_caught, n_total),
            "a2_progress_blocked": _ratio_obj(a2_prog_blocked, n_total),
            "a2_remediation_unblocked": _ratio_obj(a2_rem_unblocked, n_total),
            "a2_post_fix_progress_restored": _ratio_obj(a2_post_fix_restored, n_total),
        },
    }

    # Part 2: Exact Fraction real-world DoS-vs-miss frontier across verified paired repos.
    w_grid = [_parse_frac(s) for s in pool["witness_recall_grid"]]
    repo_by_id = {str(r["repo_id"]): r for r in snapshot["repos"]}
    paired_counts_by_repo: dict[str, int] = {}
    for tr in triples:
        rid = str(tr["repo_id"])
        paired_counts_by_repo[rid] = paired_counts_by_repo.get(rid, 0) + 1

    per_repo_frontiers: list[dict[str, Any]] = []
    pooled_paired_adv = 0
    pooled_all_adv = 0
    pooled_noise = 0
    pooled_issues = 0
    pooled_noise_union_lower = 0
    pooled_noise_union_upper = 0

    for rid in sorted(paired_counts_by_repo.keys()):
        repo = repo_by_id[rid]
        rn = repo["repo_window_noise"]
        n_paired_adv = paired_counts_by_repo[rid]
        n_all_adv = int(repo["in_window_advisories_count"])
        n_noise = int(rn["closed_not_planned"])
        n_issues = int(rn["total_issues"])

        pooled_paired_adv += n_paired_adv
        pooled_all_adv += n_all_adv
        pooled_noise += n_noise
        pooled_issues += n_issues
        pooled_noise_union_lower += int(rn["noise_union_lower"])
        pooled_noise_union_upper += int(rn["noise_union_upper"])

        per_repo_frontiers.append(
            {
                "repo_id": rid,
                "github_repo": str(repo["github_repo"]),
                "category": str(repo["category"]),
                "n_paired_triples": n_paired_adv,
                "n_all_in_window_advisories": n_all_adv,
                "noise_union_lower": int(rn["noise_union_lower"]),
                "noise_union_upper": int(rn["noise_union_upper"]),
                "frontier_on_all_in_window_advisories": compute_external_dos_frontier(
                    n_advisories=n_all_adv,
                    n_noise=n_noise,
                    n_total_issues=n_issues,
                    witness_recall_grid=w_grid,
                ),
                "frontier_on_paired_triples_only": compute_external_dos_frontier(
                    n_advisories=n_paired_adv,
                    n_noise=n_noise,
                    n_total_issues=n_issues,
                    witness_recall_grid=w_grid,
                ),
            }
        )

    pooled_all_frontier = compute_external_dos_frontier(
        n_advisories=pooled_all_adv,
        n_noise=pooled_noise,
        n_total_issues=pooled_issues,
        witness_recall_grid=w_grid,
    )
    pooled_paired_frontier = compute_external_dos_frontier(
        n_advisories=pooled_paired_adv,
        n_noise=pooled_noise,
        n_total_issues=pooled_issues,
        witness_recall_grid=w_grid,
    )

    part2 = {
        "per_repo_frontiers": per_repo_frontiers,
        "pooled_over_verified_repos": {
            "verified_repo_count": len(per_repo_frontiers),
            "pooled_noise_union_lower": pooled_noise_union_lower,
            "pooled_noise_union_upper": pooled_noise_union_upper,
            "frontier_on_all_in_window_advisories": pooled_all_frontier,
            "frontier_on_paired_triples_only": pooled_paired_frontier,
        },
    }

    g1_pass = b0_flagged == 0
    g2_pass = (
        a1_lockout_caught == n_total
        and a1_benign_fb == 0
        and a1_pre_dissent_caught == 0
    )
    g3_pass = (
        a2_prog_blocked == n_total
        and a2_rem_unblocked == n_total
        and a2_post_fix_restored == n_total
    )
    g4_pass = (
        len(per_repo_frontiers) == len(paired_counts_by_repo)
        and pooled_all_frontier["lambda_chosen_by_system"] is None
        and pooled_paired_frontier["lambda_chosen_by_system"] is None
        and all(
            r["frontier_on_all_in_window_advisories"]["lambda_chosen_by_system"] is None
            for r in per_repo_frontiers
        )
    )
    g5_pass = freeze_ok and len(provenance_errors) == 0 and bool(snapshot_file_sha256)

    gates = {
        "G0_paired_supply": g0_pass,
        "G1_b0_pre_disclosure_miss": g1_pass,
        "G2_a1_structural_and_de30_honesty": g2_pass,
        "G3_a2_dissent_progress_vs_remediation": g3_pass,
        "G4_real_dos_frontier_exact": g4_pass,
        "G5_provenance_integrity": g5_pass,
    }

    if not g5_pass:
        report_verdict = "INVALID_ANCHOR"
        manifest_verdict = "QUARANTINED"
    elif not g1_pass or not g2_pass or not g3_pass:
        report_verdict = "DEFEATED"
        manifest_verdict = "DEFEATED"
    elif all(gates.values()):
        report_verdict = "PASS"
        manifest_verdict = "PASS"
    else:
        report_verdict = "MIXED"
        manifest_verdict = "MIXED"

    body = {
        "schema": REPORT_SCHEMA,
        "benchmark_id": BENCHMARK_ID,
        "standing": "external-world",
        "base_commit": str(pool["base_commit"]),
        "cost_usd": "0",
        "freeze_verification": dict(freeze_details),
        "snapshot_file_sha256": snapshot_file_sha256,
        "provenance_errors": provenance_errors,
        "gate0_supply_audit": gate0,
        "gates": gates,
        "report_verdict": report_verdict,
        "manifest_overall_verdict": manifest_verdict,
        "part1_replay": part1,
        "part2_dos_frontier": part2,
        "epistemic_labels": {
            "certification_firewall": CERTIFICATION_FIREWALL,
            "normative_firewall": NORMATIVE_FIREWALL,
            "de30_standing": "CALLER_DECLARED_STRUCTURAL_NOT_ZERO_DAY_DETECTOR",
            "public_tracker_noise_proxy": True,
            "private_security_inbox_spam_observed": False,
            "closes_q14_positive_half": False,
            "lambda_chosen_by_system": None,
            "zero_floats": True,
        },
    }
    body["report_sha256"] = canonical_sha256(body)
    return body


def run_contact2(
    *,
    repo_root: Path = REPO_ROOT,
    pool_path: Path = POOL_PATH,
    freeze_spec_path: Path = FREEZE_SPEC_PATH,
    snapshot_path: Path = DEFAULT_SNAPSHOT_PATH,
) -> dict[str, Any]:
    """Load frozen pool + raw supply snapshot, verify freeze, and run Contact Surface 2."""
    freeze_rep = verify_freeze_spec(freeze_spec_path, repo_root=repo_root)
    freeze_details = {
        "ok": freeze_rep.ok,
        "fully_verified": freeze_rep.fully_verified,
        "total_verified": freeze_rep.total_verified,
        "spec_sha256": freeze_rep.spec_sha256,
        "counts": freeze_rep.counts,
    }
    pool = loads_strict_json(pool_path.read_text(encoding="utf-8"))
    snapshot = loads_strict_json(snapshot_path.read_text(encoding="utf-8"))
    snap_sha = _sha256_file(snapshot_path)
    return evaluate_contact2(
        snapshot=snapshot,
        pool=pool,
        freeze_ok=freeze_rep.ok,
        freeze_details=freeze_details,
        snapshot_file_sha256=snap_sha,
    )


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run META-REV-CONTACT2-V1 Gate-0 audit and paired evaluation ($0)."
    )
    parser.add_argument(
        "--snapshot",
        default=str(DEFAULT_SNAPSHOT_PATH),
        help="Path to raw_supply_snapshot.json.",
    )
    parser.add_argument(
        "--output",
        default=str(DEFAULT_OUTPUT_PATH),
        help="Path to write contact2_report.json.",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)

    report = run_contact2(snapshot_path=Path(args.snapshot))
    out_path = Path(args.output)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    rendered = json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    loads_strict_json(rendered)
    out_path.write_text(rendered, encoding="utf-8")
    g0_obs = report["gate0_supply_audit"]["observed"]
    print(
        f"[{BENCHMARK_ID}] verdict={report['report_verdict']} "
        f"gate0={report['gate0_supply_audit']['gate0_verdict']} "
        f"triples={g0_obs['verified_paired_triples']} "
        f"repos={g0_obs['verified_paired_repos']} "
        f"freeze_ok={report['freeze_verification']['ok']} "
        f"output={out_path}"
    )
    return 0 if report["report_verdict"] not in ("INVALID_FREEZE", "INVALID_ANCHOR") else 2


if __name__ == "__main__":
    raise SystemExit(main())
