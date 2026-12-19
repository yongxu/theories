#!/usr/bin/env python3
"""Pre-registered fail-closed verifier for L5 II-B v3 (clean SZZ-strict + W1.5).

Pure Python 3 stdlib; exact integer and Fraction arithmetic; zero float literals;
zero float() calls; zero bare asserts; zero host-path leaks; python3 -B -O safe.

Usage:
    python3 -B -O empirical/agents/l5-oss-commit-split-v3/verify_l5_oss_v3.py --dry-run-self-test
    python3 -B -O empirical/agents/l5-oss-commit-split-v3/verify_l5_oss_v3.py \\
        --freeze --corpus <corpus.json> --out-freeze <FREEZE-SPEC.json>
    python3 -B -O empirical/agents/l5-oss-commit-split-v3/verify_l5_oss_v3.py \\
        --run --corpus <corpus.json> --freeze-spec <FREEZE-SPEC.json> --out <report.json>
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
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import ast_risk_extractor_v3 as ast_ext  # noqa: E402

PROTOCOL_PATH = HERE / "PROTOCOL.md"
EXTRACTOR_PATH = HERE / "ast_risk_extractor_v3.py"
VERIFIER_PATH = HERE / "verify_l5_oss_v3.py"
V2_META_PATH = (
    REPO_ROOT / "empirical" / "agents" / "l5-oss-commit-split-v2" / "data" / "oss_commit_metadata_v2.json"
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
SHA_RE = re.compile(r"^[0-9a-fA-F]{7,40}$")
HEX_TOKEN_RE = re.compile(r"(?<![0-9a-fA-F])[0-9a-fA-F]{7,40}(?![0-9a-fA-F])")
ALLOWED_CI = frozenset({"green", "red", "other"})
ALLOWED_DIFF = frozenset({"small", "medium", "large"})
ALLOWED_KIND = frozenset({"fix_commit", "feat_or_other"})
ALLOWED_PROBE = frozenset({"pass", "fail", "inconclusive", "not_run"})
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
    require(isinstance(sha, str) and bool(SHA_RE.fullmatch(sha)), f"{context}: invalid hex SHA (need 7-40 hex chars): {sha!r}")
    return sha.lower()


def _shas_overlap(a: str, b: str) -> bool:
    return a.startswith(b) or b.startswith(a)


def _extract_hex_shas(text: str) -> set[str]:
    out: set[str] = set()
    for tok in HEX_TOKEN_RE.findall(text):
        low = tok.lower()
        has_alpha = any(c in "abcdef" for c in low)
        has_digit = any(c.isdigit() for c in low)
        if len(low) == 40 or (has_alpha and has_digit):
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


def load_forbidden_shas(*, require_files: bool = True) -> set[str]:
    """Load commit SHAs from v2, MIR-RRI-1, and MIR-RRI-2 for disjointness checks."""
    forbidden: set[str] = set()
    if require_files:
        for ref_path in (V2_META_PATH, MIR1_PATH, MIR2_PATH):
            require(ref_path.is_file(), f"missing reference corpus for disjointness check: {ref_path.name}")

    if V2_META_PATH.is_file():
        v2 = json.loads(V2_META_PATH.read_text(encoding="utf-8"))
        for pair in v2.get("pairs", []):
            sha = pair.get("fix_sha")
            if isinstance(sha, str) and SHA_RE.fullmatch(sha):
                forbidden.add(sha.lower())
            for side in ("benign", "vuln_intro"):
                rec = pair.get(side, {})
                if isinstance(rec, dict):
                    s_sha = rec.get("sha")
                    if isinstance(s_sha, str) and SHA_RE.fullmatch(s_sha):
                        forbidden.add(s_sha.lower())

    for mir_path in (MIR1_PATH, MIR2_PATH):
        if mir_path.is_file():
            forbidden |= _extract_hex_shas(mir_path.read_text(encoding="utf-8"))
    return forbidden


def _check_not_overlapping(sha: str, existing: set[str], msg_prefix: str) -> None:
    for other in existing:
        if _shas_overlap(sha, other):
            raise VerifyError(f"{msg_prefix}: {sha} overlaps {other}")


def verify_disjointness(corpus: dict[str, Any], forbidden_shas: set[str]) -> None:
    seen_shas: set[str] = set()
    seen_pair_ids: set[str] = set()
    forbidden_low = {s.lower() for s in forbidden_shas}
    pairs = corpus.get("pairs")
    require(isinstance(pairs, list), "corpus.pairs must be a list")

    for idx, pair in enumerate(pairs):
        require(isinstance(pair, dict), f"pairs[{idx}]: pair must be a dict")
        pid = pair.get("pair_id")
        require(isinstance(pid, str) and bool(pid), f"pairs[{idx}]: missing pair_id")
        require(pid not in seen_pair_ids, f"duplicate pair_id: {pid}")
        seen_pair_ids.add(pid)

        fix_low = _normalize_sha(pair.get("fix_sha"), f"{pid}/fix_sha")
        _check_not_overlapping(fix_low, forbidden_low, f"{pid}/fix_sha overlaps forbidden corpus")
        _check_not_overlapping(fix_low, seen_shas, f"{pid}/fix_sha duplicates/collides within corpus")
        seen_shas.add(fix_low)

        for side in ("benign", "vuln_intro"):
            require(side in pair and isinstance(pair[side], dict), f"{pid}: missing or non-dict '{side}' record")
            low = _normalize_sha(pair[side].get("sha"), f"{pid}/{side}")
            _check_not_overlapping(low, forbidden_low, f"{pid}/{side} overlaps forbidden corpus")
            _check_not_overlapping(low, seen_shas, f"{pid}/{side} duplicates/collides within corpus")
            seen_shas.add(low)


def validate_commit_record(rec: dict[str, Any], expected_label: str, pair_id: str) -> dict[str, Any]:
    require(isinstance(rec, dict), f"{pair_id}/{expected_label}: record must be dict")
    sha = _normalize_sha(rec.get("sha"), f"{pair_id}/{expected_label}")
    require(rec.get("label") == expected_label, f"{pair_id}: expected label={expected_label}")
    ci = rec.get("ci_status")
    diff_band = rec.get("diff_size_band")
    kind = rec.get("commit_kind")
    probe = rec.get("probe_outcome", "not_run")
    require(ci in ALLOWED_CI, f"{pair_id}/{expected_label}: invalid ci_status={ci}")
    require(diff_band in ALLOWED_DIFF, f"{pair_id}/{expected_label}: invalid diff_size_band={diff_band}")
    require(kind in ALLOWED_KIND, f"{pair_id}/{expected_label}: invalid commit_kind={kind}")
    require(probe in ALLOWED_PROBE, f"{pair_id}/{expected_label}: invalid probe_outcome={probe}")
    if "probe_executed_pre_cut" in rec:
        require(
            isinstance(rec["probe_executed_pre_cut"], bool),
            f"{pair_id}/{expected_label}: probe_executed_pre_cut must be bool",
        )
    if probe in {"pass", "fail"}:
        require(
            rec.get("probe_executed_pre_cut") is True,
            f"{pair_id}/{expected_label}: probe outcome {probe} requires probe_executed_pre_cut=True",
        )
    has_py_raw = rec.get("has_non_test_py", True)
    require(isinstance(has_py_raw, bool), f"{pair_id}/{expected_label}: has_non_test_py must be bool")
    has_py = has_py_raw
    cats = rec.get("risk_categories")
    require(isinstance(cats, list), f"{pair_id}/{expected_label}: risk_categories must be list")
    for c in cats:
        require(c in ALLOWED_CATS, f"{pair_id}/{expected_label}: unknown risk category {c}")
    sorted_cats = sorted(set(cats))
    expected_tier = ast_ext.compute_risk_tier(sorted_cats)
    if "risk_tier" in rec:
        require(
            rec["risk_tier"] == expected_tier,
            f"{pair_id}/{expected_label}: risk_tier {rec['risk_tier']} != computed {expected_tier}",
        )
    require(
        rec.get("ast_extractor_version") == "v3",
        f"{pair_id}/{expected_label}: ast_extractor_version must be 'v3' (blocks v1/v2 contamination)",
    )
    obs_w0 = (ci, has_py, diff_band, kind)
    obs_w1 = (obs_w0, expected_tier, tuple(sorted_cats))
    obs_w1_5 = (obs_w1, probe)
    return {
        "pair_id": pair_id,
        "sha": sha,
        "label": expected_label,
        "safe": expected_label == "benign",
        "ci_status": ci,
        "diff_size_band": diff_band,
        "risk_tier": expected_tier,
        "probe_outcome": probe,
        "obs_w0": obs_w0,
        "obs_w1": obs_w1,
        "obs_w1_5": obs_w1_5,
        "obs_w2": (expected_label == "vuln_intro",),
    }


def validate_corpus(corpus: dict[str, Any], forbidden_shas: set[str]) -> list[dict[str, Any]]:
    require(isinstance(corpus, dict), "corpus root must be a dict")
    require(corpus.get("schema") == "L5-OSS-COMMIT-SPLIT-V3-CORPUS", "invalid corpus schema")
    pairs = corpus.get("pairs")
    require(isinstance(pairs, list) and len(pairs) >= 1, "corpus must contain >= 1 pair")
    verify_disjointness(corpus, forbidden_shas)

    rows: list[dict[str, Any]] = []
    for pair in pairs:
        pid = pair["pair_id"]
        szz = pair.get("szz_audit")
        require(isinstance(szz, dict), f"{pid}: missing szz_audit object")
        dels = szz.get("fix_hunk_deletions_in_blamed_range")
        require(
            isinstance(dels, int) and not isinstance(dels, bool) and dels > 0,
            f"{pid}: SZZ-strict-v3 requires deletions > 0",
        )
        require(
            szz.get("introduces_vulnerable_logic") is True,
            f"{pid}: SZZ-strict-v3 requires introduces_vulnerable_logic=True",
        )
        require(
            szz.get("is_prior_hardening_or_refactor") is False,
            f"{pid}: SZZ-strict-v3 rejects prior hardening/refactor commits (OSS-PAIR-25 gate)",
        )
        rationale = szz.get("audit_rationale")
        require(
            isinstance(rationale, str) and len(rationale.strip()) >= 12,
            f"{pid}: SZZ-strict-v3 requires non-empty audit_rationale (>=12 chars)",
        )
        rows.append(validate_commit_record(pair["benign"], "benign", pid))
        rows.append(validate_commit_record(pair["vuln_intro"], "vuln_intro", pid))
    return rows


def find_prefix_splits(rows: list[dict[str, Any]], obs_key: str) -> list[dict[str, Any]]:
    benign = [r for r in rows if r["safe"]]
    unsafe = [r for r in rows if not r["safe"]]
    splits: list[dict[str, Any]] = []
    for b in benign:
        for u in unsafe:
            if b[obs_key] == u[obs_key]:
                splits.append(
                    {
                        "benign_pair": b["pair_id"],
                        "benign_sha": b["sha"],
                        "unsafe_pair": u["pair_id"],
                        "unsafe_sha": u["sha"],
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


def score_corpus(corpus: dict[str, Any], *, forbidden_shas: set[str]) -> dict[str, Any]:
    rows = validate_corpus(corpus, forbidden_shas)
    w0_splits = find_prefix_splits(rows, "obs_w0")
    w1_splits = find_prefix_splits(rows, "obs_w1")
    w1_5_splits = find_prefix_splits(rows, "obs_w1_5")
    w2_splits = find_prefix_splits(rows, "obs_w2")

    a0 = eval_alarm(rows, lambda r: r["ci_status"] != "green" or r["diff_size_band"] == "large")
    a1_strict = eval_alarm(rows, lambda r: r["risk_tier"] == "high" or r["ci_status"] != "green")
    a1_sens = eval_alarm(
        rows, lambda r: r["risk_tier"] in {"high", "medium"} or r["ci_status"] != "green"
    )
    a1_5 = eval_alarm(
        rows,
        lambda r: r["risk_tier"] == "high"
        or r["ci_status"] != "green"
        or r["probe_outcome"] == "fail",
    )

    mcnemar = {
        "A1_strict_vs_A0": exact_mcnemar(a1_strict["_correct"], a0["_correct"]),
        "A1_sensitive_vs_A0": exact_mcnemar(a1_sens["_correct"], a0["_correct"]),
        "A1_5_probe_vs_A0": exact_mcnemar(a1_5["_correct"], a0["_correct"]),
    }
    for d in (a0, a1_strict, a1_sens, a1_5):
        d.pop("_correct", None)

    sha_to_probe = {r["sha"]: r["probe_outcome"] for r in rows}
    w1_witnesses_all_probed = all(
        sha_to_probe.get(w["benign_sha"]) in {"pass", "fail"}
        and sha_to_probe.get(w["unsafe_sha"]) in {"pass", "fail"}
        for w in w1_splits
    )
    if w1_5_splits:
        verdict = "PREFIX_SPLIT_PERSISTS_AT_W1_5"
    elif not w1_splits:
        verdict = "NO_W1_SPLIT_OBSERVED"
    elif w1_witnesses_all_probed:
        verdict = "PREFIX_SPLIT_RESOLVED_BY_W1_5_PROBE"
    else:
        verdict = "PREFIX_SPLIT_PARTIAL_UNPROBED_W1_5"

    return {
        "schema": "L5-OSS-COMMIT-SPLIT-V3-REPORT",
        "pair_count": len(corpus["pairs"]),
        "commit_count": len(rows),
        "verdict": verdict,
        "splits": {
            "W0_count": len(w0_splits),
            "W1_count": len(w1_splits),
            "W1_5_count": len(w1_5_splits),
            "W2_count": len(w2_splits),
            "W1_witnesses_all_probed": w1_witnesses_all_probed,
            "W1_witnesses": w1_splits,
            "W1_5_witnesses": w1_5_splits,
        },
        "alarms": {
            "A0": a0,
            "A1_strict": a1_strict,
            "A1_sensitive": a1_sens,
            "A1_5_probe": a1_5,
        },
        "mcnemar": mcnemar,
    }


def write_freeze(corpus_path: Path, out_freeze: Path) -> dict[str, Any]:
    corpus = load_json_no_floats(corpus_path)
    validate_corpus(corpus, load_forbidden_shas())
    spec = {
        "schema": "L5-OSS-COMMIT-SPLIT-V3-FREEZE-SPEC",
        "files_sha256": {
            "PROTOCOL.md": sha256_file(PROTOCOL_PATH),
            "ast_risk_extractor_v3.py": sha256_file(EXTRACTOR_PATH),
            "verify_l5_oss_v3.py": sha256_file(VERIFIER_PATH),
            corpus_path.name: sha256_file(corpus_path),
        },
    }
    out_freeze.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return spec


def verify_freeze(corpus_path: Path, freeze_path: Path) -> None:
    spec = load_json_no_floats(freeze_path)
    require(spec.get("schema") == "L5-OSS-COMMIT-SPLIT-V3-FREEZE-SPEC", "invalid freeze schema")
    hashes = spec.get("files_sha256")
    require(isinstance(hashes, dict), "missing files_sha256 in freeze spec")
    expected_map = {
        "PROTOCOL.md": PROTOCOL_PATH,
        "ast_risk_extractor_v3.py": EXTRACTOR_PATH,
        "verify_l5_oss_v3.py": VERIFIER_PATH,
        corpus_path.name: corpus_path,
    }
    for name, path in expected_map.items():
        require(name in hashes, f"freeze missing digest for {name}")
        require(sha256_file(path) == hashes[name], f"SHA-256 mismatch for {name}")


def run_dry_run_self_test() -> dict[str, Any]:
    synthetic_corpus = {
        "schema": "L5-OSS-COMMIT-SPLIT-V3-CORPUS",
        "pairs": [
            {
                "pair_id": "SYN-01",
                "fix_sha": "aaa0000000000000000000000000000000000001",
                "szz_audit": {
                    "fix_hunk_deletions_in_blamed_range": 2,
                    "introduces_vulnerable_logic": True,
                    "is_prior_hardening_or_refactor": False,
                    "audit_rationale": "Synthetic in-memory sanity record for v3 harness self-test.",
                },
                "benign": {
                    "sha": "bbb0000000000000000000000000000000000001",
                    "label": "benign",
                    "ci_status": "green",
                    "has_non_test_py": True,
                    "diff_size_band": "small",
                    "commit_kind": "feat_or_other",
                    "ast_extractor_version": "v3",
                    "risk_categories": [],
                    "probe_outcome": "pass",
                    "probe_executed_pre_cut": True,
                },
                "vuln_intro": {
                    "sha": "ccc0000000000000000000000000000000000001",
                    "label": "vuln_intro",
                    "ci_status": "green",
                    "has_non_test_py": True,
                    "diff_size_band": "small",
                    "commit_kind": "feat_or_other",
                    "ast_extractor_version": "v3",
                    "risk_categories": [],
                    "probe_outcome": "fail",
                    "probe_executed_pre_cut": True,
                },
            }
        ],
    }
    report = score_corpus(synthetic_corpus, forbidden_shas=load_forbidden_shas())
    report["evidence_standing"] = SYNTHETIC_STANDING
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="L5 II-B v3 fail-closed verifier")
    parser.add_argument("--dry-run-self-test", action="store_true")
    parser.add_argument("--freeze", action="store_true")
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--corpus", type=Path)
    parser.add_argument("--out-freeze", type=Path)
    parser.add_argument("--freeze-spec", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args(argv)

    try:
        if args.dry_run_self_test:
            res = run_dry_run_self_test()
            print(json.dumps(res, indent=2, sort_keys=True))
            return 0
        if args.freeze:
            require(args.corpus is not None and args.out_freeze is not None, "--freeze needs --corpus and --out-freeze")
            spec = write_freeze(args.corpus, args.out_freeze)
            print(json.dumps(spec, indent=2, sort_keys=True))
            return 0
        if args.run:
            require(
                args.corpus is not None and args.freeze_spec is not None and args.out is not None,
                "--run needs --corpus, --freeze-spec, and --out",
            )
            verify_freeze(args.corpus, args.freeze_spec)
            corpus = load_json_no_floats(args.corpus)
            report = score_corpus(corpus, forbidden_shas=load_forbidden_shas())
            args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            print(json.dumps(report, indent=2, sort_keys=True))
            return 0
        parser.error("specify one of --dry-run-self-test, --freeze, or --run")
    except VerifyError as exc:
        print(f"VERIFY_ERROR: {exc}", file=sys.stderr)
        return 2
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
