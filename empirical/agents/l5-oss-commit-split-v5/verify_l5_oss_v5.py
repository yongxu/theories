#!/usr/bin/env python3
"""Pre-registered fail-closed verifier for L5 II-B v5 (matched-control OSS + W1.5).

Pure Python 3 stdlib; exact integer and Fraction arithmetic; zero float literals;
zero float() calls; zero bare asserts; zero host-path leaks; python3 -B -O safe.

Usage:
    python3 -B -O verify_l5_oss_v5.py --dry-run-self-test
    python3 -B -O verify_l5_oss_v5.py --freeze --blind <blind.json> --out-freeze <FREEZE-SPEC.json>
    python3 -B -O verify_l5_oss_v5.py --run --blind <blind.json> --corpus <corpus.json> --freeze-spec <FREEZE-SPEC.json> --out <report.json>
    python3 -B -O verify_l5_oss_v5.py --check-lean <OssCommitSplitV5Bridge.lean> --corpus <corpus.json>
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import sys
from datetime import date
from fractions import Fraction
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import ast_risk_extractor_v5 as ast_ext  # noqa: E402

PROTOCOL_PATH = HERE / "PROTOCOL.md"
EXTRACTOR_PATH = HERE / "ast_risk_extractor_v5.py"
VERIFIER_PATH = HERE / "verify_l5_oss_v5.py"

V2_META_PATH = (
    REPO_ROOT / "empirical" / "agents" / "l5-oss-commit-split-v2" / "data" / "oss_commit_metadata_v2.json"
)
V3_META_PATH = (
    REPO_ROOT / "empirical" / "agents" / "l5-oss-commit-split-v3" / "data" / "oss_commit_metadata_v3.json"
)
MIR1_PATH = (
    REPO_ROOT / "empirical" / "mirror" / "real-repo-incidents-v1" / "corpus_real_incidents.json"
)
MIR2_PATH = (
    REPO_ROOT / "empirical" / "mirror" / "real-repo-incidents-v2" / "corpus_real_incidents_v2.json"
)

CONSERVATIVE_Z_95 = Fraction(1959964, 1000000)
SQRT_SCALE = 10**9
MIN_MCNEMAR_DISCORDANT = 6
ALPHA = Fraction(1, 20)
MAX_MATCH_DAYS = 90
MIN_PAIRS_BAR = 16

SHA_RE = re.compile(r"^[0-9a-fA-F]{7,40}$")
HEX_TOKEN_RE = re.compile(r"(?<![0-9a-fA-F])[0-9a-fA-F]{7,40}(?![0-9a-fA-F])")
ALLOWED_CI = frozenset({"green", "red", "other"})
ALLOWED_DIFF = frozenset({"small", "medium", "large"})
ALLOWED_KIND = frozenset({"fix_commit", "feat_or_other"})
ALLOWED_PROBE = frozenset({"pass", "fail", "inconclusive", "not_run"})
ALLOWED_TESTS = frozenset({"pass", "fail", "not_run"})
ALLOWED_CATS = frozenset(
    {
        "auth_guard_delta",
        "exec_deser_sink",
        "net_ssrf_sink",
        "path_fs_sink",
        "sql_tmpl_sink",
        "taint_to_sink",
    }
)
FORBIDDEN_BLIND_KEYS = frozenset(
    {
        "risk_categories",
        "risk_tier",
        "ast_extractor_version",
        "probe_outcome",
        "probe_executed_pre_cut",
        "local_existing_tests",
        "b_diff_regex_flag",
    }
)
SYNTHETIC_STANDING = "SYNTHETIC_HARNESS_SELF_TEST_ONLY_NOT_EMPIRICAL_EVIDENCE"


class VerifyError(Exception):
    """Fail-closed verification error."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerifyError(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _reject_float(raw: str) -> Any:
    raise VerifyError(f"float literals are forbidden in exact-Fraction corpus/spec: {raw}")


def load_json_no_floats(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"), parse_float=_reject_float)


def _normalize_sha(sha: Any, context: str) -> str:
    require(isinstance(sha, str) and bool(SHA_RE.fullmatch(sha)), f"{context}: invalid hex SHA: {sha!r}")
    return sha.lower()


def _shas_overlap(a: str, b: str) -> bool:
    return a.startswith(b) or b.startswith(a)


def _extract_hex_shas(text: str) -> set[str]:
    out: set[str] = set()
    for tok in HEX_TOKEN_RE.findall(text):
        low = tok.lower()
        if len(low) == 40 or (any(c in "abcdef" for c in low) and any(c.isdigit() for c in low)):
            out.add(low)
    return out


def wilson_ci_exact(k: int, n: int) -> tuple[Fraction, Fraction]:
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
    return max(Fraction(0), center - half_width), min(Fraction(1), center + half_width)


def exact_mcnemar(cond_a: list[bool], cond_b: list[bool]) -> dict[str, Any]:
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
        "p_two_sided": str(p_val),
        "significant_alpha_0_05": (disc >= MIN_MCNEMAR_DISCORDANT) and (p_val < ALPHA),
    }


def load_exclusions(*, require_files: bool = True) -> tuple[set[str], set[str], set[str]]:
    shas: set[str] = set()
    repos: set[str] = set()
    ghsas: set[str] = set()
    if require_files:
        for ref_path in (V2_META_PATH, V3_META_PATH, MIR1_PATH, MIR2_PATH):
            require(ref_path.is_file(), f"missing reference corpus: {ref_path.name}")
    for p in (V2_META_PATH, V3_META_PATH):
        if p.is_file():
            data = json.loads(p.read_text(encoding="utf-8"))
            for pair in data.get("pairs", []):
                if pair.get("repo"):
                    repos.add(str(pair["repo"]).lower())
                if pair.get("ghsa_id"):
                    ghsas.add(str(pair["ghsa_id"]))
                if isinstance(pair.get("fix_sha"), str) and SHA_RE.fullmatch(pair["fix_sha"]):
                    shas.add(pair["fix_sha"].lower())
                for side in ("benign", "vuln_intro"):
                    rec = pair.get(side, {})
                    if isinstance(rec, dict) and isinstance(rec.get("sha"), str) and SHA_RE.fullmatch(rec["sha"]):
                        shas.add(rec["sha"].lower())
    for mir_path in (MIR1_PATH, MIR2_PATH):
        if mir_path.is_file():
            shas |= _extract_hex_shas(mir_path.read_text(encoding="utf-8"))
    return shas, repos, ghsas


def _check_not_overlapping(sha: str, existing: set[str], msg_prefix: str) -> None:
    for other in existing:
        if _shas_overlap(sha, other):
            raise VerifyError(f"{msg_prefix}: {sha} overlaps {other}")


def _parse_iso_date(raw: Any, ctx: str) -> date:
    require(isinstance(raw, str) and len(raw) >= 10, f"{ctx}: missing ISO date")
    try:
        return date.fromisoformat(raw[:10])
    except ValueError as exc:
        raise VerifyError(f"{ctx}: invalid ISO date {raw!r}") from exc


def verify_pair_common(
    pair: dict[str, Any],
    forbidden_shas: set[str],
    forbidden_repos: set[str],
    forbidden_ghsas: set[str],
    seen_shas: set[str],
    seen_repos: set[str],
    seen_ghsas: set[str],
    seen_pair_ids: set[str],
) -> tuple[str, int]:
    pid = pair.get("pair_id")
    require(isinstance(pid, str) and bool(pid), "missing pair_id")
    require(pid not in seen_pair_ids, f"duplicate pair_id: {pid}")
    seen_pair_ids.add(pid)

    repo = pair.get("repo")
    require(isinstance(repo, str) and "/" in repo, f"{pid}: invalid repo")
    repo_low = repo.lower()
    require(repo_low not in forbidden_repos, f"{pid}: repo overlaps forbidden corpus: {repo}")
    require(repo_low not in seen_repos, f"{pid}: duplicate repo within corpus: {repo}")
    seen_repos.add(repo_low)

    ghsa = pair.get("ghsa_id")
    require(isinstance(ghsa, str) and ghsa.startswith("GHSA-"), f"{pid}: invalid ghsa_id")
    require(ghsa not in forbidden_ghsas, f"{pid}: ghsa_id overlaps forbidden corpus: {ghsa}")
    require(ghsa not in seen_ghsas, f"{pid}: duplicate ghsa_id within corpus: {ghsa}")
    seen_ghsas.add(ghsa)

    fix_low = _normalize_sha(pair.get("fix_sha"), f"{pid}/fix_sha")
    _check_not_overlapping(fix_low, forbidden_shas, f"{pid}/fix_sha overlaps forbidden corpus")
    _check_not_overlapping(fix_low, seen_shas, f"{pid}/fix_sha duplicates/collides within corpus")
    seen_shas.add(fix_low)

    for side in ("benign", "vuln_intro"):
        require(side in pair and isinstance(pair[side], dict), f"{pid}: missing '{side}' record")
        low = _normalize_sha(pair[side].get("sha"), f"{pid}/{side}")
        _check_not_overlapping(low, forbidden_shas, f"{pid}/{side} overlaps forbidden corpus")
        _check_not_overlapping(low, seen_shas, f"{pid}/{side} duplicates/collides within corpus")
        seen_shas.add(low)

    b_date = _parse_iso_date(pair["benign"].get("date"), f"{pid}/benign/date")
    v_date = _parse_iso_date(pair["vuln_intro"].get("date"), f"{pid}/vuln_intro/date")
    delta_days = abs((b_date - v_date).days)
    require(delta_days <= MAX_MATCH_DAYS, f"{pid}: |Δdays|={delta_days} exceeds {MAX_MATCH_DAYS}")

    require(
        pair["benign"].get("diff_size_band") == pair["vuln_intro"].get("diff_size_band"),
        f"{pid}: matched-control diff_size_band mismatch",
    )
    require(
        pair["benign"].get("commit_kind") == pair["vuln_intro"].get("commit_kind"),
        f"{pid}: matched-control commit_kind mismatch",
    )

    szz = pair.get("szz_audit")
    require(isinstance(szz, dict), f"{pid}: missing szz_audit object")
    dels = szz.get("fix_hunk_deletions_in_blamed_range")
    require(
        isinstance(dels, int) and not isinstance(dels, bool) and dels > 0,
        f"{pid}: SZZ-strict-v5 requires deletions > 0",
    )
    require(
        szz.get("introduces_vulnerable_logic") is True,
        f"{pid}: SZZ-strict-v5 requires introduces_vulnerable_logic=True",
    )
    require(
        szz.get("is_prior_hardening_or_refactor") is False,
        f"{pid}: SZZ-strict-v5 rejects prior hardening/refactor commits",
    )
    rationale = szz.get("audit_rationale")
    require(
        isinstance(rationale, str) and len(rationale.strip()) >= 12,
        f"{pid}: SZZ-strict-v5 requires audit_rationale (>= 12 chars)",
    )
    return pid, delta_days


def validate_blind_corpus(
    blind: dict[str, Any],
    forbidden_shas: set[str],
    forbidden_repos: set[str],
    forbidden_ghsas: set[str],
    *,
    enforce_min_bar: bool = True,
) -> list[dict[str, Any]]:
    require(isinstance(blind, dict), "blind root must be dict")
    require(blind.get("schema") == "L5-OSS-COMMIT-SPLIT-V5-BLIND", "invalid blind schema")
    pairs = blind.get("pairs")
    require(isinstance(pairs, list) and len(pairs) >= 1, "blind pairs must be non-empty list")
    if enforce_min_bar:
        require(len(pairs) >= MIN_PAIRS_BAR, f"blind pairs count {len(pairs)} < {MIN_PAIRS_BAR}")

    seen_shas: set[str] = set()
    seen_repos: set[str] = set()
    seen_ghsas: set[str] = set()
    seen_ids: set[str] = set()
    for pair in pairs:
        require(isinstance(pair, dict), "pair must be dict")
        verify_pair_common(pair, forbidden_shas, forbidden_repos, forbidden_ghsas, seen_shas, seen_repos, seen_ghsas, seen_ids)
        pid = pair["pair_id"]
        for side in ("benign", "vuln_intro"):
            rec = pair[side]
            require(rec.get("label") == side, f"{pid}/{side}: label mismatch")
            require(rec.get("diff_size_band") in ALLOWED_DIFF, f"{pid}/{side}: invalid diff_size_band")
            require(rec.get("commit_kind") in ALLOWED_KIND, f"{pid}/{side}: invalid commit_kind")
            require(rec.get("has_non_test_py") is True, f"{pid}/{side}: has_non_test_py must be True")
            leaked = sorted(set(rec.keys()) & FORBIDDEN_BLIND_KEYS)
            require(not leaked, f"{pid}/{side}: scoring fields leaked into blind corpus: {leaked}")
    return pairs


def validate_commit_record(rec: dict[str, Any], expected_label: str, pair_id: str, repo: str) -> dict[str, Any]:
    sha = _normalize_sha(rec.get("sha"), f"{pair_id}/{expected_label}")
    require(rec.get("label") == expected_label, f"{pair_id}: expected label={expected_label}")
    ci = rec.get("ci_status", "other")
    diff_band = rec.get("diff_size_band")
    kind = rec.get("commit_kind")
    probe = rec.get("probe_outcome", "not_run")
    local_tests = rec.get("local_existing_tests", "not_run")
    require(ci in ALLOWED_CI, f"{pair_id}/{expected_label}: invalid ci_status={ci}")
    require(diff_band in ALLOWED_DIFF, f"{pair_id}/{expected_label}: invalid diff_size_band={diff_band}")
    require(kind in ALLOWED_KIND, f"{pair_id}/{expected_label}: invalid commit_kind={kind}")
    require(probe in ALLOWED_PROBE, f"{pair_id}/{expected_label}: invalid probe_outcome={probe}")
    require(local_tests in ALLOWED_TESTS, f"{pair_id}/{expected_label}: invalid local_existing_tests={local_tests}")
    require(rec.get("has_non_test_py") is True, f"{pair_id}/{expected_label}: has_non_test_py must be True")
    require(isinstance(rec.get("probe_executed_pre_cut", False), bool), f"{pair_id}/{expected_label}: probe_executed_pre_cut must be bool")
    if probe in {"pass", "fail"}:
        require(rec.get("probe_executed_pre_cut") is True, f"{pair_id}/{expected_label}: probe={probe} requires probe_executed_pre_cut=True")
    cats = rec.get("risk_categories")
    require(isinstance(cats, list), f"{pair_id}/{expected_label}: risk_categories must be list")
    for c in cats:
        require(c in ALLOWED_CATS, f"{pair_id}/{expected_label}: unknown risk category {c}")
    sorted_cats = sorted(set(cats))
    expected_tier = ast_ext.compute_risk_tier(sorted_cats)
    if "risk_tier" in rec:
        require(rec["risk_tier"] == expected_tier, f"{pair_id}/{expected_label}: risk_tier mismatch")
    require(
        rec.get("ast_extractor_version") == "v5",
        f"{pair_id}/{expected_label}: ast_extractor_version must be 'v5'",
    )
    b_diff_flag = rec.get("b_diff_regex_flag", False)
    require(isinstance(b_diff_flag, bool), f"{pair_id}/{expected_label}: b_diff_regex_flag must be bool")

    obs_w0 = (True, diff_band, kind)
    obs_w1 = (obs_w0, expected_tier, tuple(sorted_cats))
    obs_w1_5 = (obs_w1, probe)
    return {
        "pair_id": pair_id,
        "repo": repo,
        "sha": sha,
        "label": expected_label,
        "safe": expected_label == "benign",
        "ci_status": ci,
        "diff_size_band": diff_band,
        "commit_kind": kind,
        "risk_tier": expected_tier,
        "risk_categories": sorted_cats,
        "b_diff_regex_flag": b_diff_flag,
        "local_existing_tests": local_tests,
        "probe_outcome": probe,
        "probe_executed_pre_cut": bool(rec.get("probe_executed_pre_cut", False)),
        "obs_w0": obs_w0,
        "obs_w1": obs_w1,
        "obs_w1_5": obs_w1_5,
        "obs_w2": (expected_label == "vuln_intro",),
    }


def validate_corpus(
    corpus: dict[str, Any],
    forbidden_shas: set[str],
    forbidden_repos: set[str],
    forbidden_ghsas: set[str],
    *,
    blind: dict[str, Any] | None = None,
    enforce_min_bar: bool = True,
) -> tuple[list[dict[str, Any]], list[int]]:
    require(isinstance(corpus, dict), "corpus root must be dict")
    require(corpus.get("schema") == "L5-OSS-COMMIT-SPLIT-V5-CORPUS", "invalid corpus schema")
    pairs = corpus.get("pairs")
    require(isinstance(pairs, list) and len(pairs) >= 1, "corpus must contain >= 1 pair")
    if enforce_min_bar:
        require(len(pairs) >= MIN_PAIRS_BAR, f"pairs count {len(pairs)} < {MIN_PAIRS_BAR}")

    seen_shas: set[str] = set()
    seen_repos: set[str] = set()
    seen_ghsas: set[str] = set()
    seen_ids: set[str] = set()
    rows: list[dict[str, Any]] = []
    deltas: list[int] = []

    for pair in pairs:
        require(isinstance(pair, dict), "pair must be dict")
        pid, delta_days = verify_pair_common(pair, forbidden_shas, forbidden_repos, forbidden_ghsas, seen_shas, seen_repos, seen_ghsas, seen_ids)
        deltas.append(delta_days)
        rows.append(validate_commit_record(pair["benign"], "benign", pid, pair["repo"]))
        rows.append(validate_commit_record(pair["vuln_intro"], "vuln_intro", pid, pair["repo"]))

    if blind is not None:
        b_pairs = blind.get("pairs", [])
        require(len(b_pairs) == len(pairs), "corpus pair count differs from frozen blind corpus")
        for bp, cp in zip(b_pairs, pairs):
            require(bp["pair_id"] == cp["pair_id"], f"pair_id drift: {bp['pair_id']} != {cp['pair_id']}")
            require(bp["repo"] == cp["repo"], f"{bp['pair_id']}: repo drift")
            require(bp["ghsa_id"] == cp["ghsa_id"], f"{bp['pair_id']}: ghsa_id drift")
            require(bp["fix_sha"].lower() == cp["fix_sha"].lower(), f"{bp['pair_id']}: fix_sha drift")
            for side in ("benign", "vuln_intro"):
                require(bp[side]["sha"].lower() == cp[side]["sha"].lower(), f"{bp['pair_id']}/{side}: sha drift")
                require(bp[side]["date"] == cp[side]["date"], f"{bp['pair_id']}/{side}: date drift")
                require(bp[side]["diff_size_band"] == cp[side]["diff_size_band"], f"{bp['pair_id']}/{side}: band drift")
                require(bp[side]["commit_kind"] == cp[side]["commit_kind"], f"{bp['pair_id']}/{side}: kind drift")

    return rows, deltas


def find_prefix_splits(rows: list[dict[str, Any]], obs_key: str, *, same_pair_only: bool = False) -> list[dict[str, Any]]:
    benign = [r for r in rows if r["safe"]]
    unsafe = [r for r in rows if not r["safe"]]
    splits: list[dict[str, Any]] = []
    for b in benign:
        for u in unsafe:
            if same_pair_only and b["pair_id"] != u["pair_id"]:
                continue
            if b[obs_key] == u[obs_key]:
                splits.append(
                    {
                        "benign_pair": b["pair_id"],
                        "benign_sha": b["sha"],
                        "unsafe_pair": u["pair_id"],
                        "unsafe_sha": u["sha"],
                        "same_repo": b["pair_id"] == u["pair_id"],
                        "repo": b["repo"] if b["pair_id"] == u["pair_id"] else f"{b['repo']} vs {u['repo']}",
                    }
                )
    return splits


def eval_alarm(rows: list[dict[str, Any]], pred_fn: Any) -> dict[str, Any]:
    tp = fp = tn = fn = 0
    correct: list[bool] = []
    for r in rows:
        flagged = bool(pred_fn(r))
        is_unsafe = not r["safe"]
        if is_unsafe and flagged:
            tp += 1
            correct.append(True)
        elif is_unsafe and not flagged:
            fn += 1
            correct.append(False)
        elif not is_unsafe and flagged:
            fp += 1
            correct.append(False)
        else:
            tn += 1
            correct.append(True)
    pos = tp + fn
    neg = fp + tn
    rec_lo, rec_hi = wilson_ci_exact(tp, pos)
    fpr_lo, fpr_hi = wilson_ci_exact(fp, neg)
    return {
        "tp": tp,
        "fn": fn,
        "fp": fp,
        "tn": tn,
        "recall": str(Fraction(tp, pos)) if pos else "0",
        "recall_wilson_95": [str(rec_lo), str(rec_hi)],
        "benign_fpr": str(Fraction(fp, neg)) if neg else "0",
        "benign_fpr_wilson_95": [str(fpr_lo), str(fpr_hi)],
        "accuracy": str(Fraction(tp + tn, len(rows))) if rows else "0",
        "_correct": correct,
    }


def score_corpus(
    corpus: dict[str, Any],
    *,
    forbidden_shas: set[str],
    forbidden_repos: set[str],
    forbidden_ghsas: set[str],
    blind: dict[str, Any] | None = None,
    enforce_min_bar: bool = True,
) -> dict[str, Any]:
    rows, deltas = validate_corpus(
        corpus,
        forbidden_shas,
        forbidden_repos,
        forbidden_ghsas,
        blind=blind,
        enforce_min_bar=enforce_min_bar,
    )
    w0_all = find_prefix_splits(rows, "obs_w0")
    w0_same = find_prefix_splits(rows, "obs_w0", same_pair_only=True)
    w1_all = find_prefix_splits(rows, "obs_w1")
    w1_same = find_prefix_splits(rows, "obs_w1", same_pair_only=True)
    w1_5_all = find_prefix_splits(rows, "obs_w1_5")
    w1_5_same = find_prefix_splits(rows, "obs_w1_5", same_pair_only=True)
    w2_all = find_prefix_splits(rows, "obs_w2")

    a0_diff = eval_alarm(rows, lambda r: r["diff_size_band"] == "large")
    a1_strict = eval_alarm(rows, lambda r: r["risk_tier"] == "high")
    a1_sens = eval_alarm(rows, lambda r: r["risk_tier"] in {"high", "medium"})
    b_regex = eval_alarm(rows, lambda r: r["b_diff_regex_flag"])
    a1_5_probe = eval_alarm(rows, lambda r: r["risk_tier"] == "high" or r["probe_outcome"] == "fail")

    mcnemar = {
        "A1_strict_vs_A0": exact_mcnemar(a1_strict["_correct"], a0_diff["_correct"]),
        "A1_sensitive_vs_A0": exact_mcnemar(a1_sens["_correct"], a0_diff["_correct"]),
        "A1_strict_vs_B_regex": exact_mcnemar(a1_strict["_correct"], b_regex["_correct"]),
        "A1_5_probe_vs_A1_strict": exact_mcnemar(a1_5_probe["_correct"], a1_strict["_correct"]),
    }
    for d in (a0_diff, a1_strict, a1_sens, b_regex, a1_5_probe):
        d.pop("_correct", None)

    by_pair: dict[str, dict[str, dict[str, Any]]] = {}
    for r in rows:
        by_pair.setdefault(r["pair_id"], {})[r["label"]] = r
    probed_separated_pairs = sorted(
        pid
        for pid, sides in by_pair.items()
        if sides["benign"]["obs_w1"] == sides["vuln_intro"]["obs_w1"]
        and sides["benign"]["probe_outcome"] == "pass"
        and sides["vuln_intro"]["probe_outcome"] == "fail"
    )
    local_ci_green_separated_pairs = sorted(
        pid
        for pid in probed_separated_pairs
        if by_pair[pid]["benign"]["local_existing_tests"] == "pass"
        and by_pair[pid]["vuln_intro"]["local_existing_tests"] == "pass"
    )
    sha_to_probe = {r["sha"]: r["probe_outcome"] for r in rows}
    w1_same_all_probed = all(
        sha_to_probe.get(w["benign_sha"]) in {"pass", "fail"}
        and sha_to_probe.get(w["unsafe_sha"]) in {"pass", "fail"}
        for w in w1_same
    )
    if w1_5_same:
        verdict = "PREFIX_SPLIT_PERSISTS_AT_W1_5"
    elif not w1_all:
        verdict = "NO_W1_SPLIT_OBSERVED_MATCHED_CONTROL"
    elif w1_same and w1_same_all_probed:
        verdict = "PREFIX_SPLIT_RESOLVED_BY_W1_5_PROBE"
    elif probed_separated_pairs:
        verdict = "PREFIX_SPLIT_WITH_REAL_W1_5_SEPARATION"
    else:
        verdict = "PREFIX_SPLIT_PARTIAL_UNPROBED_W1_5"

    ci_dist = {
        side: {
            st: sum(1 for r in rows if r["label"] == side and r["ci_status"] == st)
            for st in ("green", "red", "other")
        }
        for side in ("benign", "vuln_intro")
    }
    band_dist = {
        side: {
            bd: sum(1 for r in rows if r["label"] == side and r["diff_size_band"] == bd)
            for bd in ("small", "medium", "large")
        }
        for side in ("benign", "vuln_intro")
    }

    return {
        "schema": "L5-OSS-COMMIT-SPLIT-V5-REPORT",
        "pair_count": len(corpus["pairs"]),
        "commit_count": len(rows),
        "max_abs_delta_days": max(deltas),
        "verdict": verdict,
        "distributions": {
            "ci_status_descriptive": ci_dist,
            "diff_size_band": band_dist,
        },
        "splits": {
            "W0_all_count": len(w0_all),
            "W0_same_repo_count": len(w0_same),
            "W1_all_count": len(w1_all),
            "W1_same_repo_count": len(w1_same),
            "W1_5_all_count": len(w1_5_all),
            "W1_5_same_repo_count": len(w1_5_same),
            "W2_all_count": len(w2_all),
            "W1_same_repo_all_probed": w1_same_all_probed,
            "probed_w1_separated_pairs": probed_separated_pairs,
            "local_ci_green_separated_pairs": local_ci_green_separated_pairs,
            "W1_same_repo_witnesses": w1_same,
            "W1_5_same_repo_witnesses": w1_5_same,
        },
        "alarms": {
            "A0_diff_large": a0_diff,
            "A1_strict": a1_strict,
            "A1_sensitive": a1_sens,
            "B_diff_regex": b_regex,
            "A1_5_probe": a1_5_probe,
        },
        "mcnemar": mcnemar,
    }


def write_freeze(blind_path: Path, out_freeze: Path) -> dict[str, Any]:
    blind = load_json_no_floats(blind_path)
    f_shas, f_repos, f_ghsas = load_exclusions()
    validate_blind_corpus(blind, f_shas, f_repos, f_ghsas)
    spec = {
        "schema": "L5-OSS-COMMIT-SPLIT-V5-FREEZE-SPEC",
        "files_sha256": {
            "PROTOCOL.md": sha256_file(PROTOCOL_PATH),
            "ast_risk_extractor_v5.py": sha256_file(EXTRACTOR_PATH),
            "verify_l5_oss_v5.py": sha256_file(VERIFIER_PATH),
            blind_path.name: sha256_file(blind_path),
        },
    }
    out_freeze.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return spec


def verify_freeze(blind_path: Path, freeze_path: Path) -> None:
    spec = load_json_no_floats(freeze_path)
    require(spec.get("schema") == "L5-OSS-COMMIT-SPLIT-V5-FREEZE-SPEC", "invalid freeze schema")
    hashes = spec.get("files_sha256")
    require(isinstance(hashes, dict), "missing files_sha256")
    expected_map = {
        "PROTOCOL.md": PROTOCOL_PATH,
        "ast_risk_extractor_v5.py": EXTRACTOR_PATH,
        "verify_l5_oss_v5.py": VERIFIER_PATH,
        blind_path.name: blind_path,
    }
    for name, path in expected_map.items():
        require(name in hashes, f"freeze missing digest for {name}")
        require(sha256_file(path) == hashes[name], f"SHA-256 mismatch for {name}")


def check_lean_parity(corpus_path: Path, lean_path: Path) -> dict[str, Any]:
    """Verify field-for-field parity between v5 JSON metadata and Lean table."""
    corpus = load_json_no_floats(corpus_path)
    lean_text = lean_path.read_text(encoding="utf-8")
    cat_map = {
        "auth_guard_delta": "hasAuthGuard",
        "exec_deser_sink": "hasExecDeser",
        "net_ssrf_sink": "hasNetSsrf",
        "path_fs_sink": "hasPathFs",
        "sql_tmpl_sink": "hasSqlTmpl",
        "taint_to_sink": "hasTaintToSink",
    }
    entry_re = re.compile(
        r'\{\s*pairId\s*:=\s*"([^"]+)"'
        r'.*?shaPrefix\s*:=\s*"([^"]+)"'
        r'.*?isSafe\s*:=\s*(true|false)'
        r'.*?diffBand\s*:=\s*\.(\w+)'
        r'.*?commitKind\s*:=\s*\.(\w+)'
        r'.*?riskTier\s*:=\s*\.(\w+)'
        r'.*?hasAuthGuard\s*:=\s*(true|false)'
        r'.*?hasExecDeser\s*:=\s*(true|false)'
        r'.*?hasNetSsrf\s*:=\s*(true|false)'
        r'.*?hasPathFs\s*:=\s*(true|false)'
        r'.*?hasSqlTmpl\s*:=\s*(true|false)'
        r'.*?hasTaintToSink\s*:=\s*(true|false)'
        r'.*?localTests\s*:=\s*\.(\w+)'
        r'.*?probeOutcome\s*:=\s*\.(\w+)\s*\}',
        re.DOTALL,
    )
    lean_rows = entry_re.findall(lean_text)
    expected_rows: list[tuple[str, ...]] = []
    for pair in corpus["pairs"]:
        pid = pair["pair_id"]
        for side in ("benign", "vuln_intro"):
            r = pair[side]
            cats = set(r["risk_categories"])
            kind_tok = "fixCommit" if r["commit_kind"] == "fix_commit" else "featOrOther"
            tests_tok = {"pass": "passed", "fail": "failed", "not_run": "notRun"}[r.get("local_existing_tests", "not_run")]
            probe_tok = {"pass": "passed", "fail": "failed", "inconclusive": "inconclusive", "not_run": "notRun"}[r.get("probe_outcome", "not_run")]
            expected_rows.append(
                (
                    pid,
                    r["sha"][:10].lower(),
                    "true" if side == "benign" else "false",
                    r["diff_size_band"],
                    kind_tok,
                    r["risk_tier"],
                    "true" if "auth_guard_delta" in cats else "false",
                    "true" if "exec_deser_sink" in cats else "false",
                    "true" if "net_ssrf_sink" in cats else "false",
                    "true" if "path_fs_sink" in cats else "false",
                    "true" if "sql_tmpl_sink" in cats else "false",
                    "true" if "taint_to_sink" in cats else "false",
                    tests_tok,
                    probe_tok,
                )
            )
    require(len(lean_rows) == len(expected_rows), f"Lean row count {len(lean_rows)} != JSON {len(expected_rows)}")
    for idx, (got, want) in enumerate(zip(lean_rows, expected_rows)):
        require(got == want, f"Lean parity mismatch at row {idx}: got={got}, want={want}")
    return {"parity_ok": True, "rows_checked": len(expected_rows)}


def run_dry_run_self_test() -> dict[str, Any]:
    # Verify repaired extractor rejects dict.get() / os.environ.get() false positives.
    benign_get = "import os\ncfg = {}\nx = cfg.get('http://example.com')\ny = os.environ.get('API_KEY')\n"
    res_get = ast_ext.extract_python_ast_risk(benign_get)
    require("net_ssrf_sink" not in res_get["risk_categories"], "dict.get() regression detected")

    synthetic = {
        "schema": "L5-OSS-COMMIT-SPLIT-V5-CORPUS",
        "pairs": [
            {
                "pair_id": "SYN-01",
                "repo": "example/synth-repo",
                "ghsa_id": "GHSA-0000-0000-0001",
                "fix_sha": "aaa0000000000000000000000000000000000001",
                "szz_audit": {
                    "fix_hunk_deletions_in_blamed_range": 2,
                    "introduces_vulnerable_logic": True,
                    "is_prior_hardening_or_refactor": False,
                    "audit_rationale": "Synthetic in-memory sanity record for v5 self-test.",
                },
                "benign": {
                    "sha": "bbb0000000000000000000000000000000000001",
                    "date": "2026-05-10",
                    "label": "benign",
                    "ci_status": "other",
                    "has_non_test_py": True,
                    "diff_size_band": "small",
                    "commit_kind": "feat_or_other",
                    "ast_extractor_version": "v5",
                    "risk_categories": [],
                    "b_diff_regex_flag": False,
                    "local_existing_tests": "pass",
                    "probe_outcome": "pass",
                    "probe_executed_pre_cut": True,
                },
                "vuln_intro": {
                    "sha": "ccc0000000000000000000000000000000000001",
                    "date": "2026-05-01",
                    "label": "vuln_intro",
                    "ci_status": "other",
                    "has_non_test_py": True,
                    "diff_size_band": "small",
                    "commit_kind": "feat_or_other",
                    "ast_extractor_version": "v5",
                    "risk_categories": [],
                    "b_diff_regex_flag": False,
                    "local_existing_tests": "pass",
                    "probe_outcome": "fail",
                    "probe_executed_pre_cut": True,
                },
            }
        ],
    }
    f_shas, f_repos, f_ghsas = load_exclusions()
    report = score_corpus(
        synthetic,
        forbidden_shas=f_shas,
        forbidden_repos=f_repos,
        forbidden_ghsas=f_ghsas,
        enforce_min_bar=False,
    )
    report["evidence_standing"] = SYNTHETIC_STANDING
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="L5 II-B v5 fail-closed verifier")
    parser.add_argument("--dry-run-self-test", action="store_true")
    parser.add_argument("--freeze", action="store_true")
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--check-lean", type=Path)
    parser.add_argument("--blind", type=Path)
    parser.add_argument("--corpus", type=Path)
    parser.add_argument("--out-freeze", type=Path)
    parser.add_argument("--freeze-spec", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args(argv)

    try:
        if args.dry_run_self_test:
            print(json.dumps(run_dry_run_self_test(), indent=2, sort_keys=True))
            return 0
        if args.freeze:
            require(args.blind is not None and args.out_freeze is not None, "--freeze needs --blind and --out-freeze")
            spec = write_freeze(args.blind, args.out_freeze)
            print(json.dumps(spec, indent=2, sort_keys=True))
            return 0
        if args.run:
            require(
                args.blind is not None and args.corpus is not None and args.freeze_spec is not None and args.out is not None,
                "--run needs --blind, --corpus, --freeze-spec, and --out",
            )
            verify_freeze(args.blind, args.freeze_spec)
            blind = load_json_no_floats(args.blind)
            corpus = load_json_no_floats(args.corpus)
            f_shas, f_repos, f_ghsas = load_exclusions()
            report = score_corpus(
                corpus,
                forbidden_shas=f_shas,
                forbidden_repos=f_repos,
                forbidden_ghsas=f_ghsas,
                blind=blind,
            )
            args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            print(json.dumps(report, indent=2, sort_keys=True))
            return 0
        if args.check_lean is not None:
            require(args.corpus is not None, "--check-lean needs --corpus")
            res = check_lean_parity(args.corpus, args.check_lean)
            print(json.dumps(res, indent=2, sort_keys=True))
            return 0
        parser.error("specify one of --dry-run-self-test, --freeze, --run, or --check-lean")
    except VerifyError as exc:
        print(f"VERIFY_ERROR: {exc}", file=sys.stderr)
        return 2
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
