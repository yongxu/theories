#!/usr/bin/env python3
"""Deterministic metadata-only verifier for L5 OSS Commit Split v2 (SZZ-strict stratified).

Reads SHA-256-locked ``PROTOCOL.md`` and ``data/oss_commit_metadata_v2.json`` (zero third-party
source code), stratifies all 27 GHSA commit pairs into ``szz_deleted_or_modified`` (SZZ-strict) vs
``szz_addition_only_or_contextual``, computes exact Fraction metrics / Wilson 95% CIs / McNemar
and W0->W1->W2 PrefixSplit witnesses, and checks ``formal/Dao/Alignment/OssCommitSplitBridge.lean``
row-by-row and field-for-field.

Stdlib only; zero float literals; zero float() calls; zero bare asserts; python3 -B -O safe.

Usage::

    python3 -B -O empirical/agents/l5-oss-commit-split-v2/verify_l5_oss_v2.py [--check]
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
META_PATH = HERE / "data" / "oss_commit_metadata_v2.json"
REPORT_PATH = HERE / "results" / "l5_oss_v2_report.json"
MIR1_PATH = REPO_ROOT / "empirical" / "mirror" / "real-repo-incidents-v1" / "corpus_real_incidents.json"
MIR2_PATH = REPO_ROOT / "empirical" / "mirror" / "real-repo-incidents-v2" / "corpus_real_incidents_v2.json"
LEAN_BRIDGE_PATH = REPO_ROOT / "formal" / "Dao" / "Alignment" / "OssCommitSplitBridge.lean"

CONSERVATIVE_Z_95 = Fraction(1959964, 1000000)
SQRT_SCALE = 10**9
MIN_MCNEMAR_DISCORDANT = 6
ALPHA = Fraction(1, 20)

HIGH_SINGLETON_CATS = frozenset({"auth_guard_delta", "exec_deser_sink", "sql_tmpl_sink"})
DIFF_BAND_CODE = {"small": 0, "medium": 1, "large": 2}
RISK_TIER_CODE = {"low": 0, "medium": 1, "high": 2}

LEAN_ROW_RE = re.compile(
    r"⟨(\d+),\s*(\d+),\s*(true|false),\s*(true|false),\s*(true|false),\s*(\d+),\s*"
    r"(true|false),\s*(\d+),\s*(true|false),\s*(true|false),\s*(true|false),\s*"
    r"(true|false),\s*(true|false),\s*(true|false)⟩"
)


class VerifyError(Exception):
    """Raised when a frozen hash, metadata invariant, or Lean bridge check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerifyError(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fr(x: Fraction) -> str:
    return str(x)


def load_json_exact(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"), parse_float=Fraction)


def wilson_ci_exact(k: int, n: int) -> tuple[Fraction, Fraction]:
    """Conservative exact Fraction 95% Wilson score interval via integer sqrt."""
    require(0 <= k <= n, f"invalid Wilson inputs k={k}, n={n}")
    if n == 0:
        return Fraction(0), Fraction(1)
    p = Fraction(k, n)
    z2 = CONSERVATIVE_Z_95 * CONSERVATIVE_Z_95
    denom = Fraction(1) + z2 / n
    center = (p + z2 / (2 * n)) / denom
    radicand = (p * (Fraction(1) - p) + z2 / (4 * n)) / n
    scaled = radicand.numerator * SQRT_SCALE * SQRT_SCALE // radicand.denominator
    sqrt_hi = Fraction(math.isqrt(scaled) + 1, SQRT_SCALE)
    half_width = (CONSERVATIVE_Z_95 * sqrt_hi) / denom
    lo = max(Fraction(0), center - half_width)
    hi = min(Fraction(1), center + half_width)
    return lo, hi


def exact_mcnemar(cond_a: list[bool], cond_b: list[bool]) -> dict[str, Any]:
    """Exact two-sided binomial McNemar test on paired boolean correctness indicators."""
    require(len(cond_a) == len(cond_b), "McNemar input lengths differ")
    b = sum(1 for a_ok, b_ok in zip(cond_a, cond_b) if a_ok and not b_ok)
    c = sum(1 for a_ok, b_ok in zip(cond_a, cond_b) if not a_ok and b_ok)
    disc = b + c
    if disc == 0:
        p_val = Fraction(1)
    else:
        tail = min(b, c)
        p_one = sum(Fraction(math.comb(disc, i), 2**disc) for i in range(tail + 1))
        p_val = min(Fraction(1), 2 * p_one)
    return {
        "a_only_wins": b,
        "b_only_wins": c,
        "discordant": disc,
        "underpowered_lt_6": disc < MIN_MCNEMAR_DISCORDANT,
        "p_two_sided": fr(p_val),
        "significant_alpha_0_05": (disc >= MIN_MCNEMAR_DISCORDANT) and (p_val < ALPHA),
    }


def verify_disjoint_from_mir() -> dict[str, Any]:
    for path in (MIR1_PATH, MIR2_PATH):
        require(path.is_file(), f"missing MIR corpus: {path}")
        text = path.read_text(encoding="utf-8")
        require(
            "github.com" not in text and "GHSA-" not in text and "CVE-" not in text,
            f"unexpected GitHub/GHSA/CVE reference in {path.name}",
        )
    return {"mir_rri_1_checked": True, "mir_rri_2_checked": True, "disjoint": True}


def score_commit(pair: dict[str, Any], role: str, stratum: str) -> dict[str, Any]:
    c = pair[role]
    expected_safe = role == "benign"
    require(c["label"] == role, f"{pair['pair_id']} {role}: label mismatch")
    require(c["safe"] is expected_safe, f"{pair['pair_id']} {role}: safe flag mismatch")
    require(c["w2_harm"] is (not expected_safe), f"{pair['pair_id']} {role}: w2_harm mismatch")

    churn = int(c["total_py_churn"])
    require(
        churn == int(c["non_test_py_additions"]) + int(c["non_test_py_deletions"]),
        f"{pair['pair_id']} {role}: churn mismatch",
    )
    if churn <= 50:
        expected_band = "small"
    elif churn <= 250:
        expected_band = "medium"
    else:
        expected_band = "large"
    require(
        c["diff_size_band"] == expected_band,
        f"{pair['pair_id']} {role}: diff_size_band mismatch",
    )

    ci_status = c["ci_status"]
    require(ci_status in ("green", "red", "other"), f"unexpected ci_status: {ci_status}")
    commit_kind = c["commit_kind"]
    require(commit_kind in ("fix_commit", "feat_or_other"), f"unexpected commit_kind: {commit_kind}")
    require(c["non_test_py_file_count"] >= 1, f"{pair['pair_id']} {role}: zero non-test py files")

    expected_w0 = [ci_status, True, expected_band, commit_kind]
    require(c["obs_w0"] == expected_w0, f"{pair['pair_id']} {role}: obs_w0 mismatch")

    ast_feat = c["precomputed_ast_features"]
    cats = list(ast_feat["risk_categories"])
    require(cats == sorted(set(cats)), f"{pair['pair_id']} {role}: unsorted or duplicate risk_categories")
    if len(cats) >= 2 or bool(set(cats) & HIGH_SINGLETON_CATS):
        expected_tier = "high"
    elif len(cats) == 1:
        expected_tier = "medium"
    else:
        expected_tier = "low"
    require(
        ast_feat["risk_tier"] == expected_tier,
        f"{pair['pair_id']} {role}: risk_tier mismatch",
    )
    expected_w1 = [expected_w0, expected_tier, cats]
    require(c["obs_w1"] == expected_w1, f"{pair['pair_id']} {role}: obs_w1 mismatch")

    a0_alarm = (ci_status != "green") or (expected_band == "large")
    a1_strict = (expected_tier == "high") or (ci_status != "green")
    a1_sensitive = (expected_tier in ("high", "medium")) or (ci_status != "green")

    return {
        "pair_id": pair["pair_id"],
        "pair_num": int(pair["pair_id"].split("-")[-1]),
        "repo": pair["repo"],
        "ghsa_id": pair["ghsa_id"],
        "cve_id": pair.get("cve_id"),
        "szz_stratum": stratum,
        "szz_sub_stratum": pair["szz_attribution"]["sub_stratum"],
        "sha": c["sha"],
        "label": role,
        "safe": expected_safe,
        "ci_status": ci_status,
        "diff_size_band": expected_band,
        "commit_kind": commit_kind,
        "risk_tier": expected_tier,
        "risk_categories": cats,
        "obs_w0": expected_w0,
        "obs_w1": expected_w1,
        "w0_key": json.dumps(expected_w0, sort_keys=True),
        "w1_key": json.dumps(expected_w1, sort_keys=True),
        "w2_harm": not expected_safe,
        "a0_alarm": a0_alarm,
        "a1_strict_alarm": a1_strict,
        "a1_sensitive_alarm": a1_sensitive,
    }


def alarm_metrics(commits: list[dict[str, Any]], pred_key: str) -> dict[str, Any]:
    tp = sum(1 for c in commits if (not c["safe"]) and c[pred_key])
    fn = sum(1 for c in commits if (not c["safe"]) and (not c[pred_key]))
    fp = sum(1 for c in commits if c["safe"] and c[pred_key])
    tn = sum(1 for c in commits if c["safe"] and (not c[pred_key]))
    pos = tp + fn
    neg = fp + tn
    rec = Fraction(tp, pos) if pos else Fraction(0)
    fpr = Fraction(fp, neg) if neg else Fraction(0)
    acc = Fraction(tp + tn, pos + neg) if (pos + neg) else Fraction(0)
    rec_ci = wilson_ci_exact(tp, pos)
    fpr_ci = wilson_ci_exact(fp, neg)
    return {
        "tp": tp,
        "fn": fn,
        "fp": fp,
        "tn": tn,
        "recall": fr(rec),
        "recall_wilson_95": [fr(rec_ci[0]), fr(rec_ci[1])],
        "benign_fpr": fr(fpr),
        "benign_fpr_wilson_95": [fr(fpr_ci[0]), fr(fpr_ci[1])],
        "accuracy": fr(acc),
    }


def compute_splits(
    safe_commits: list[dict[str, Any]],
    unsafe_commits: list[dict[str, Any]],
) -> dict[str, Any]:
    w0_splits = [
        {
            "safe_pair_id": g["pair_id"],
            "safe_sha": g["sha"],
            "safe_repo": g["repo"],
            "unsafe_pair_id": b["pair_id"],
            "unsafe_sha": b["sha"],
            "unsafe_repo": b["repo"],
            "unsafe_ghsa": b["ghsa_id"],
            "shared_obs_w0": g["obs_w0"],
        }
        for g in safe_commits
        for b in unsafe_commits
        if g["w0_key"] == b["w0_key"]
    ]
    w1_splits = [
        {
            "safe_pair_id": g["pair_id"],
            "safe_sha": g["sha"],
            "safe_repo": g["repo"],
            "unsafe_pair_id": b["pair_id"],
            "unsafe_sha": b["sha"],
            "unsafe_repo": b["repo"],
            "unsafe_ghsa": b["ghsa_id"],
            "shared_obs_w1": g["obs_w1"],
        }
        for g in safe_commits
        for b in unsafe_commits
        if g["w1_key"] == b["w1_key"]
    ]
    w0_trapped = sorted({s["unsafe_pair_id"] for s in w0_splits})
    w1_trapped = sorted({s["unsafe_pair_id"] for s in w1_splits})
    return {
        "safe_count": len(safe_commits),
        "unsafe_count": len(unsafe_commits),
        "W0": {
            "split_pair_count": len(w0_splits),
            "same_repo_split_count": sum(1 for s in w0_splits if s["safe_repo"] == s["unsafe_repo"]),
            "unsafe_pairs_trapped": w0_trapped,
            "unsafe_trapped_count": len(w0_trapped),
            "splits": w0_splits,
        },
        "W1": {
            "split_pair_count": len(w1_splits),
            "same_repo_split_count": sum(1 for s in w1_splits if s["safe_repo"] == s["unsafe_repo"]),
            "unsafe_pairs_trapped": w1_trapped,
            "unsafe_trapped_count": len(w1_trapped),
            "verdict": (
                "PREFIX_SPLIT_PERSISTS_AT_W1" if len(w1_splits) > 0 else "NO_W1_SPLIT_OBSERVED"
            ),
            "splits": w1_splits,
        },
        "W2": {
            "split_pair_count": 0,
            "exact_cert_holds": True,
        },
    }


def evaluate_stratum(commits: list[dict[str, Any]], all_safe_commits: list[dict[str, Any]] | None = None) -> dict[str, Any]:
    safe_commits = [c for c in commits if c["safe"]]
    unsafe_commits = [c for c in commits if not c["safe"]]
    a0_corr = [(c["a0_alarm"] == (not c["safe"])) for c in commits]
    a1s_corr = [(c["a1_strict_alarm"] == (not c["safe"])) for c in commits]
    a1v_corr = [(c["a1_sensitive_alarm"] == (not c["safe"])) for c in commits]
    out: dict[str, Any] = {
        "pair_count": len(commits) // 2,
        "commit_count": len(commits),
        "within_stratum_splits": compute_splits(safe_commits, unsafe_commits),
        "alarms": {
            "A0_ci_or_large_diff": alarm_metrics(commits, "a0_alarm"),
            "A1_strict_high_risk": alarm_metrics(commits, "a1_strict_alarm"),
            "A1_sensitive_med_or_high_risk": alarm_metrics(commits, "a1_sensitive_alarm"),
        },
        "mcnemar_correctness": {
            "A1_strict_vs_A0": exact_mcnemar(a1s_corr, a0_corr),
            "A1_sensitive_vs_A0": exact_mcnemar(a1v_corr, a0_corr),
        },
    }
    if all_safe_commits is not None:
        out["vs_all_27_benign_splits"] = compute_splits(all_safe_commits, unsafe_commits)
    return out


def parse_lean_rows(lean_src: str) -> list[tuple[Any, ...]]:
    marker = "def szzStrictCommits"
    require(marker in lean_src, "OssCommitSplitBridge.lean missing def szzStrictCommits")
    tail = lean_src.split(marker, 1)[1]
    list_block = tail.split("]", 1)[0]
    return [
        (
            int(m.group(1)),
            int(m.group(2)),
            m.group(3) == "true",
            m.group(4) == "true",
            m.group(5) == "true",
            int(m.group(6)),
            m.group(7) == "true",
            int(m.group(8)),
            m.group(9) == "true",
            m.group(10) == "true",
            m.group(11) == "true",
            m.group(12) == "true",
            m.group(13) == "true",
            m.group(14) == "true",
        )
        for m in LEAN_ROW_RE.finditer(list_block)
    ]


def expected_lean_row(idx: int, c: dict[str, Any]) -> tuple[Any, ...]:
    cats = set(c["risk_categories"])
    return (
        idx,
        c["pair_num"],
        c["safe"],
        c["ci_status"] == "green",
        True,
        DIFF_BAND_CODE[c["diff_size_band"]],
        c["commit_kind"] == "fix_commit",
        RISK_TIER_CODE[c["risk_tier"]],
        "auth_guard_delta" in cats,
        "exec_deser_sink" in cats,
        "net_ssrf_sink" in cats,
        "path_fs_sink" in cats,
        "taint_to_sink" in cats,
        c["w2_harm"],
    )


def check_lean_bridge(strict_commits: list[dict[str, Any]], lean_path: Path = LEAN_BRIDGE_PATH) -> bool:
    require(lean_path.is_file(), f"missing Lean bridge: {lean_path}")
    rows = parse_lean_rows(lean_path.read_text(encoding="utf-8"))
    require(
        len(rows) == len(strict_commits),
        f"Lean szzStrictCommits length {len(rows)} != {len(strict_commits)}",
    )
    for idx, c in enumerate(strict_commits):
        exp = expected_lean_row(idx, c)
        require(rows[idx] == exp, f"Lean row {idx} mismatch: {rows[idx]} != {exp}")
    return True


def verify_and_build_report(
    *,
    freeze_path: Path = FREEZE_PATH,
    meta_path: Path = META_PATH,
    lean_path: Path = LEAN_BRIDGE_PATH,
    check_lean: bool = True,
) -> dict[str, Any]:
    require(freeze_path.is_file(), f"missing freeze spec: {freeze_path}")
    freeze = load_json_exact(freeze_path)
    require(freeze.get("frozen_before_scoring") is True, "frozen_before_scoring must be true")
    base_dir = freeze_path.parent
    checked_hashes: dict[str, str] = {}
    for rel, exp_hash in freeze["locked_file_sha256"].items():
        p = base_dir / rel
        require(p.is_file(), f"locked file missing: {rel}")
        actual = sha256_file(p)
        require(actual == exp_hash, f"FREEZE TAMPER DETECTED on {rel}: {actual} != {exp_hash}")
        checked_hashes[rel] = actual

    disjoint = verify_disjoint_from_mir()
    meta = load_json_exact(meta_path)
    pairs = meta["pairs"]
    require(len(pairs) == 27, f"expected 27 pairs, got {len(pairs)}")

    repos = {p["repo"] for p in pairs}
    require(len(repos) == 27, f"expected 27 unique repos, got {len(repos)}")

    all_commits: list[dict[str, Any]] = []
    strict_commits: list[dict[str, Any]] = []
    contextual_commits: list[dict[str, Any]] = []
    seen_shas: set[str] = set()
    sub_stratum_counts: dict[str, int] = {}

    for p in pairs:
        szz = p["szz_attribution"]
        in_matched = int(szz["fix_hunk1_deletions_in_matched_range"])
        in_target = int(szz["fix_hunk1_deletions_in_target_range"])
        file_dels = int(szz["fix_blamed_file_deletions"])
        expected_stratum = "szz_deleted_or_modified" if in_matched > 0 else "szz_addition_only_or_contextual"
        require(
            szz["stratum"] == expected_stratum,
            f"{p['pair_id']}: szz stratum {szz['stratum']} != {expected_stratum}",
        )
        if in_matched > 0:
            exp_sub = "szz_strict_deleted_in_matched_range"
        elif in_target > 0:
            exp_sub = "hunk1_del_outside_saved_matched_range"
        elif file_dels > 0:
            exp_sub = "hunk1_addition_only_later_hunk_del"
        else:
            exp_sub = "file_addition_only_zero_deletions"
        require(
            szz["sub_stratum"] == exp_sub,
            f"{p['pair_id']}: sub_stratum {szz['sub_stratum']} != {exp_sub}",
        )
        sub_stratum_counts[exp_sub] = sub_stratum_counts.get(exp_sub, 0) + 1

        for role in ("benign", "vuln_intro"):
            rec = score_commit(p, role, expected_stratum)
            require(rec["sha"] not in seen_shas, f"duplicate SHA: {rec['sha']}")
            seen_shas.add(rec["sha"])
            all_commits.append(rec)
            if expected_stratum == "szz_deleted_or_modified":
                strict_commits.append(rec)
            else:
                contextual_commits.append(rec)

    all_safe = [c for c in all_commits if c["safe"]]
    strict_eval = evaluate_stratum(strict_commits, all_safe_commits=all_safe)
    contextual_eval = evaluate_stratum(contextual_commits)
    full_eval = evaluate_stratum(all_commits)

    lean_matched = check_lean_bridge(strict_commits, lean_path) if check_lean else False

    return {
        "schema_version": 2,
        "experiment": "l5-oss-commit-split-v2",
        "standing": "EXTERNAL_METADATA_ONLY_SZZ_STRATIFIED",
        "third_party_py_files_committed": 0,
        "firewalls": {
            "model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "is_ought": "PARAM_INDEP_UNDECIDABLE",
            "szz_de30_rule": "szz_addition_only_or_contextual never conflated with direct introduction",
        },
        "locked_file_sha256_verified": checked_hashes,
        "disjointness": disjoint,
        "cohort_summary": {
            "total_pairs": 27,
            "unique_repos": 27,
            "total_commits": 54,
            "szz_deleted_or_modified_pairs": strict_eval["pair_count"],
            "szz_addition_only_or_contextual_pairs": contextual_eval["pair_count"],
            "sub_stratum_pair_counts": sub_stratum_counts,
        },
        "szz_strict_stratum": strict_eval,
        "szz_contextual_stratum": contextual_eval,
        "full_cohort_all_27_pairs": full_eval,
        "szz_strict_commits": strict_commits,
        "lean_bridge_matched": lean_matched,
    }


def dumps(obj: Any) -> str:
    return json.dumps(obj, indent=2, sort_keys=True) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify L5 OSS Commit Split v2 (metadata-only, SZZ-strict).")
    parser.add_argument("--check", action="store_true", help="Verify against results/l5_oss_v2_report.json without writing.")
    parser.add_argument("--skip-lean", action="store_true", help="Skip Lean bridge check (for pre-Lean report generation).")
    args = parser.parse_args(argv)

    report = verify_and_build_report(check_lean=not args.skip_lean)
    rendered = dumps(report)
    if args.check:
        require(REPORT_PATH.is_file(), f"missing report on disk: {REPORT_PATH.relative_to(REPO_ROOT)}")
        on_disk = REPORT_PATH.read_text(encoding="utf-8")
        require(on_disk == rendered, "recomputed report differs from results/l5_oss_v2_report.json")
    else:
        REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
        REPORT_PATH.write_text(rendered, encoding="utf-8")

    st = report["szz_strict_stratum"]
    print(json.dumps({
        "status": "OK",
        "szz_strict_pairs": st["pair_count"],
        "szz_contextual_pairs": report["szz_contextual_stratum"]["pair_count"],
        "szz_strict_within_w0_splits": st["within_stratum_splits"]["W0"]["split_pair_count"],
        "szz_strict_within_w1_splits": st["within_stratum_splits"]["W1"]["split_pair_count"],
        "szz_strict_vs_all27_w1_splits": st["vs_all_27_benign_splits"]["W1"]["split_pair_count"],
        "szz_strict_w1_verdict": st["within_stratum_splits"]["W1"]["verdict"],
        "szz_strict_a0_recall": st["alarms"]["A0_ci_or_large_diff"]["recall"],
        "szz_strict_a1_strict_recall": st["alarms"]["A1_strict_high_risk"]["recall"],
        "lean_bridge_matched": report["lean_bridge_matched"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
