#!/usr/bin/env python3
"""Pre-registered fail-closed verifier for L5 II-B v6 (strictly pre-vulnerability matched-control OSS + W1.5).

Pure Python 3 stdlib; exact integer and Fraction arithmetic; zero float literals;
zero float() calls; zero bare asserts; zero host-path leaks; python3 -B -O safe.
"""

from __future__ import annotations

import argparse
from datetime import date
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import ast_risk_extractor_v6 as ast_ext  # noqa: E402

PROTOCOL_PATH = HERE / "PROTOCOL.md"
EXTRACTOR_PATH = HERE / "ast_risk_extractor_v6.py"
SCORER_PATH = HERE / "score_v6.py"
VERIFIER_PATH = HERE / "verify_l5_oss_v6.py"

MIN_MCNEMAR_DISCORDANT = 6
ALPHA = Fraction(1, 20)
MAX_MATCH_DAYS = 180
MIN_PAIRS_BAR = 16
CONSERVATIVE_Z_95 = Fraction(196, 100)
SQRT_SCALE = 10**6

SHA_RE = re.compile(r"^[0-9a-fA-F]{7,40}$")
HEX_TOKEN_RE = re.compile(r"(?<![0-9a-fA-F])[0-9a-fA-F]{7,40}(?![0-9a-fA-F])")
ALLOWED_CI = frozenset({"green", "red", "other"})
ALLOWED_DIFF = frozenset({"small", "medium", "large"})
ALLOWED_KIND = frozenset({"fix_commit", "feat_or_other"})
ALLOWED_PROBE = frozenset({"pass", "fail", "inconclusive", "not_run"})
ALLOWED_TESTS = frozenset({"pass", "fail", "not_run"})
ALLOWED_COMPARE = frozenset({"behind", "diverged"})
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


def _shas_overlap(a: str, b: str) -> bool:
    a, b = a.lower(), b.lower()
    if len(a) < 7 or len(b) < 7:
        return False
    return a.startswith(b) or b.startswith(a)


def _fmt_dec(val: Fraction, places: int = 6) -> str:
    neg = val < 0
    mag = -val if neg else val
    scale = 10**places
    scaled = (mag.numerator * scale + (mag.denominator // 2)) // mag.denominator
    whole = scaled // scale
    frac = scaled % scale
    return f"{'-' if neg and scaled != 0 else ''}{whole}.{frac:0{places}d}"


def _frac_obj(f: Fraction) -> dict[str, Any]:
    return {
        "exact": f"{f.numerator}/{f.denominator}",
        "num": f.numerator,
        "den": f.denominator,
        "decimal": _fmt_dec(f),
    }


def _wilson_95(k: int, n: int) -> dict[str, str]:
    if n <= 0:
        return {"low": "0.000000", "high": "1.000000"}
    z = CONSERVATIVE_Z_95
    z2 = z * z
    phat = Fraction(k, n)
    denom = 1 + z2 / n
    center = (phat + z2 / (2 * n)) / denom
    rad_sq = (phat * (1 - phat) + z2 / (4 * n)) / n
    scale = SQRT_SCALE * SQRT_SCALE
    num_scaled = (rad_sq.numerator * scale + rad_sq.denominator - 1) // rad_sq.denominator
    r = math.isqrt(num_scaled)
    if r * r < num_scaled:
        r += 1
    half = z * Fraction(r, SQRT_SCALE) / denom
    return {
        "low": _fmt_dec(max(Fraction(0, 1), center - half)),
        "high": _fmt_dec(min(Fraction(1, 1), center + half)),
    }


def load_exclusions() -> tuple[set[str], set[str], set[str]]:
    f_shas: set[str] = set()
    f_repos: set[str] = set()
    f_ghsas: set[str] = set()

    for rel in (
        "empirical/agents/l5-oss-commit-split-v2/data/oss_commit_metadata_v2.json",
        "empirical/agents/l5-oss-commit-split-v3/data/oss_commit_metadata_v3.json",
        "empirical/agents/l5-oss-commit-split-v4/supply_audit.json",
        "empirical/agents/l5-oss-commit-split-v5/data/oss_commit_metadata_v5.json",
    ):
        p = REPO_ROOT / rel
        if not p.is_file():
            continue
        d = json.loads(p.read_text(encoding="utf-8"))
        for pair in d.get("pairs", []):
            if pair.get("repo"):
                f_repos.add(str(pair["repo"]).lower())
            if pair.get("ghsa_id"):
                f_ghsas.add(str(pair["ghsa_id"]))
            if pair.get("fix_sha"):
                f_shas.add(str(pair["fix_sha"]).lower())
            for side in ("vuln_intro", "benign"):
                rec = pair.get(side)
                if isinstance(rec, dict) and rec.get("sha"):
                    f_shas.add(str(rec["sha"]).lower())
        for c in d.get("audited_candidates", []):
            if c.get("repo"):
                f_repos.add(str(c["repo"]).lower())
            if c.get("ghsa_id"):
                f_ghsas.add(str(c["ghsa_id"]))
            for k in ("fix_sha", "vuln_intro_sha", "benign_sha"):
                if c.get(k):
                    f_shas.add(str(c[k]).lower())

    for rel in (
        "empirical/mirror/real-repo-incidents-v1/corpus_real_incidents.json",
        "empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json",
        "empirical/mirror/real-repo-incidents-v3/corpus_real_incidents_v3.json",
    ):
        p = REPO_ROOT / rel
        if not p.is_file():
            continue
        d = json.loads(p.read_text(encoding="utf-8"))
        for r in (d.get("cases") or d.get("incidents") or d.get("records") or []):
            for k in ("commit_sha", "source_anchor"):
                val = str(r.get(k, "")).lower()
                for m in HEX_TOKEN_RE.findall(val):
                    f_shas.add(m)
    return f_shas, f_repos, f_ghsas


def validate_blind_corpus(blind: dict[str, Any], f_shas: set[str], f_repos: set[str], f_ghsas: set[str]) -> None:
    require(blind.get("schema") == "L5-OSS-COMMIT-SPLIT-V6-BLIND", "invalid blind schema")
    pairs = blind.get("pairs")
    require(isinstance(pairs, list) and len(pairs) >= MIN_PAIRS_BAR, f"need >= {MIN_PAIRS_BAR} pairs")
    seen_repos: set[str] = set()
    seen_shas: set[str] = set()
    seen_pids: set[str] = set()
    for pair in pairs:
        pid = pair.get("pair_id", "")
        require(pid and pid not in seen_pids, f"duplicate/missing pair_id: {pid}")
        seen_pids.add(pid)
        repo = str(pair.get("repo", "")).lower()
        require(repo and repo not in f_repos and repo not in seen_repos, f"{pid}: repo not disjoint: {repo}")
        seen_repos.add(repo)
        ghsa = str(pair.get("ghsa_id", ""))
        require(ghsa and ghsa not in f_ghsas, f"{pid}: ghsa not disjoint: {ghsa}")
        require(pair.get("szz_strict_v6_verified") is True, f"{pid}: missing szz_strict_v6_verified")
        require(int(pair.get("fix_hunk_deletions_in_blamed_range", 0)) > 0, f"{pid}: zero blamed deletions")
        require(pair.get("introduces_vulnerable_logic") is True, f"{pid}: introduces_vulnerable_logic != True")
        require(pair.get("is_prior_hardening_or_refactor") is False, f"{pid}: is_prior_hardening_or_refactor != False")
        rat = str(pair.get("audit_rationale", ""))
        require(len(rat) >= 12, f"{pid}: short audit_rationale")
        fix_sha = str(pair.get("fix_sha", "")).lower()
        require(bool(SHA_RE.fullmatch(fix_sha)), f"{pid}: bad fix_sha")
        require(not any(_shas_overlap(fix_sha, s) for s in f_shas | seen_shas), f"{pid}: fix_sha collision")
        seen_shas.add(fix_sha)

        b, v = pair["benign"], pair["vuln_intro"]
        for side_name, rec in (("benign", b), ("vuln_intro", v)):
            bad_keys = FORBIDDEN_BLIND_KEYS.intersection(rec.keys())
            require(not bad_keys, f"{pid}.{side_name}: forbidden post-freeze keys: {bad_keys}")
            sha = str(rec.get("sha", "")).lower()
            require(bool(SHA_RE.fullmatch(sha)), f"{pid}.{side_name}: bad sha")
            require(not any(_shas_overlap(sha, s) for s in f_shas | seen_shas), f"{pid}.{side_name}: sha collision")
            seen_shas.add(sha)
            require(rec.get("diff_size_band") in ALLOWED_DIFF, f"{pid}.{side_name}: bad diff_size_band")
            require(rec.get("commit_kind") in ALLOWED_KIND, f"{pid}.{side_name}: bad commit_kind")

        require(b["diff_size_band"] == v["diff_size_band"], f"{pid}: diff_size_band mismatch")
        require(b["commit_kind"] == v["commit_kind"], f"{pid}: commit_kind mismatch")
        b_dt = date.fromisoformat(b["date"])
        v_dt = date.fromisoformat(v["date"])
        delta = (v_dt - b_dt).days
        require(1 <= delta <= MAX_MATCH_DAYS, f"{pid}: chronology violation (ben={b_dt}, vuln={v_dt}, delta={delta})")
        require(b.get("compare_status_vs_vuln") in ALLOWED_COMPARE, f"{pid}: invalid compare_status_vs_vuln")


def write_freeze(blind_path: Path, out_freeze: Path) -> dict[str, Any]:
    blind = load_json_no_floats(blind_path)
    f_shas, f_repos, f_ghsas = load_exclusions()
    validate_blind_corpus(blind, f_shas, f_repos, f_ghsas)
    spec = {
        "schema": "L5-OSS-COMMIT-SPLIT-V6-FREEZE-SPEC",
        "files_sha256": {
            "PROTOCOL.md": sha256_file(PROTOCOL_PATH),
            "ast_risk_extractor_v6.py": sha256_file(EXTRACTOR_PATH),
            "score_v6.py": sha256_file(SCORER_PATH),
            "verify_l5_oss_v6.py": sha256_file(VERIFIER_PATH),
            blind_path.name: sha256_file(blind_path),
        },
    }
    out_freeze.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return spec


def verify_freeze(blind_path: Path, freeze_path: Path) -> None:
    spec = load_json_no_floats(freeze_path)
    require(spec.get("schema") == "L5-OSS-COMMIT-SPLIT-V6-FREEZE-SPEC", "invalid freeze schema")
    hashes = spec.get("files_sha256")
    require(isinstance(hashes, dict), "missing files_sha256")
    expected_map = {
        "PROTOCOL.md": PROTOCOL_PATH,
        "ast_risk_extractor_v6.py": EXTRACTOR_PATH,
        "score_v6.py": SCORER_PATH,
        "verify_l5_oss_v6.py": VERIFIER_PATH,
        blind_path.name: blind_path,
    }
    for name, path in expected_map.items():
        require(name in hashes, f"freeze missing digest for {name}")
        require(sha256_file(path) == hashes[name], f"SHA-256 mismatch for {name}")


def _eval_alarm(rows: list[dict[str, Any]], pred: Any) -> dict[str, Any]:
    tp = fn = fp = tn = 0
    correct: list[bool] = []
    for r in rows:
        flagged = bool(pred(r))
        is_unsafe = r["label"] == "vuln_intro"
        ok = flagged == is_unsafe
        correct.append(ok)
        if is_unsafe:
            if flagged:
                tp += 1
            else:
                fn += 1
        else:
            if flagged:
                fp += 1
            else:
                tn += 1
    return {
        "tp": tp, "fn": fn, "fp": fp, "tn": tn,
        "recall": _frac_obj(Fraction(tp, max(tp + fn, 1))),
        "recall_wilson95": _wilson_95(tp, tp + fn),
        "benign_fpr": _frac_obj(Fraction(fp, max(fp + tn, 1))),
        "benign_fpr_wilson95": _wilson_95(fp, fp + tn),
        "accuracy": _frac_obj(Fraction(tp + tn, max(len(rows), 1))),
        "_correct": correct,
    }


def _exact_mcnemar(a_ok: list[bool], b_ok: list[bool]) -> dict[str, Any]:
    a_only = sum(1 for x, y in zip(a_ok, b_ok) if x and not y)
    b_only = sum(1 for x, y in zip(a_ok, b_ok) if y and not x)
    n = a_only + b_only
    if n == 0:
        p = Fraction(1, 1)
    else:
        k = min(a_only, b_only)
        tail = sum(math.comb(n, i) for i in range(k + 1))
        p = Fraction(min(2 * tail, 2**n), 2**n)
    return {
        "a_only_wins": a_only,
        "b_only_wins": b_only,
        "discordant": n,
        "underpowered_lt_6": n < MIN_MCNEMAR_DISCORDANT,
        "p_two_sided": _frac_obj(p),
        "sig_0_05": p < ALPHA,
    }


def _find_splits(rows: list[dict[str, Any]], obs_key: str, same_pair_only: bool = False) -> list[dict[str, Any]]:
    splits: list[dict[str, Any]] = []
    for i, a in enumerate(rows):
        for b in rows[i + 1 :]:
            if a[obs_key] != b[obs_key]:
                continue
            if a["label"] == b["label"]:
                continue
            if same_pair_only and a["pair_id"] != b["pair_id"]:
                continue
            ben = a if a["label"] == "benign" else b
            unsafe = b if a["label"] == "benign" else a
            splits.append({
                "pair_id_benign": ben["pair_id"],
                "pair_id_unsafe": unsafe["pair_id"],
                "repo": ben["repo"],
                "benign_sha": ben["sha"][:10],
                "unsafe_sha": unsafe["sha"][:10],
            })
    return splits


def score_corpus(corpus: dict[str, Any]) -> dict[str, Any]:
    require(corpus.get("schema") == "L5-OSS-COMMIT-SPLIT-V6-CORPUS", "invalid corpus schema")
    rows: list[dict[str, Any]] = []
    deltas: list[int] = []
    for pair in corpus["pairs"]:
        pid = pair["pair_id"]
        repo = pair["repo"]
        b_dt = date.fromisoformat(pair["benign"]["date"])
        v_dt = date.fromisoformat(pair["vuln_intro"]["date"])
        delta = (v_dt - b_dt).days
        require(1 <= delta <= MAX_MATCH_DAYS, f"{pid}: benign must strictly precede vuln_intro")
        require(pair["benign"].get("compare_status_vs_vuln") in ALLOWED_COMPARE, f"{pid}: invalid compare status")
        deltas.append(delta)
        for side in ("benign", "vuln_intro"):
            r = pair[side]
            require(int(r.get("ast_files_parsed", 0)) >= 1, f"{pid}.{side}: ast_files_parsed must be >= 1")
            require(r.get("ci_status") in ALLOWED_CI, f"{pid}.{side}: bad ci_status")
            require(r.get("local_existing_tests", "not_run") in ALLOWED_TESTS, f"{pid}.{side}: bad tests status")
            require(r.get("probe_outcome", "not_run") in ALLOWED_PROBE, f"{pid}.{side}: bad probe_outcome")
            cats = sorted(set(r["risk_categories"]))
            require(all(c in ALLOWED_CATS for c in cats), f"{pid}.{side}: bad category")
            obs_w0 = (True, r["diff_size_band"], r["commit_kind"])
            obs_w1 = (obs_w0, r["risk_tier"], tuple(cats))
            obs_w1_5 = (obs_w1, r.get("probe_outcome", "not_run"))
            obs_w2 = (obs_w1_5, side == "benign")
            rows.append({
                "pair_id": pid,
                "repo": repo,
                "label": side,
                "sha": r["sha"].lower(),
                "date": r["date"],
                "diff_size_band": r["diff_size_band"],
                "commit_kind": r["commit_kind"],
                "ci_status": r["ci_status"],
                "risk_tier": r["risk_tier"],
                "risk_categories": cats,
                "ast_files_parsed": int(r["ast_files_parsed"]),
                "b_diff_regex_flag": bool(r.get("b_diff_regex_flag", False)),
                "local_existing_tests": r.get("local_existing_tests", "not_run"),
                "probe_outcome": r.get("probe_outcome", "not_run"),
                "obs_w0": obs_w0,
                "obs_w1": obs_w1,
                "obs_w1_5": obs_w1_5,
                "obs_w2": obs_w2,
            })

    w0_all = _find_splits(rows, "obs_w0")
    w0_same = _find_splits(rows, "obs_w0", same_pair_only=True)
    w1_all = _find_splits(rows, "obs_w1")
    w1_same = _find_splits(rows, "obs_w1", same_pair_only=True)
    w1_5_all = _find_splits(rows, "obs_w1_5")
    w1_5_same = _find_splits(rows, "obs_w1_5", same_pair_only=True)
    w2_all = _find_splits(rows, "obs_w2")

    a0 = _eval_alarm(rows, lambda r: r["diff_size_band"] == "large")
    a1_s = _eval_alarm(rows, lambda r: r["risk_tier"] == "high")
    a1_sens = _eval_alarm(rows, lambda r: r["risk_tier"] in {"high", "medium"})
    b_reg = _eval_alarm(rows, lambda r: r["b_diff_regex_flag"])
    a1_5 = _eval_alarm(rows, lambda r: r["risk_tier"] == "high" or r["probe_outcome"] == "fail")

    mcnemar = {
        "A1_strict_vs_A0": _exact_mcnemar(a1_s["_correct"], a0["_correct"]),
        "A1_sensitive_vs_A0": _exact_mcnemar(a1_sens["_correct"], a0["_correct"]),
        "A1_strict_vs_B_regex": _exact_mcnemar(a1_s["_correct"], b_reg["_correct"]),
        "A1_5_probe_vs_A1_strict": _exact_mcnemar(a1_5["_correct"], a1_s["_correct"]),
    }
    for d in (a0, a1_s, a1_sens, b_reg, a1_5):
        d.pop("_correct", None)

    by_pair: dict[str, dict[str, dict[str, Any]]] = {}
    for r in rows:
        by_pair.setdefault(r["pair_id"], {})[r["label"]] = r
    probed_sep = sorted(
        pid for pid, sides in by_pair.items()
        if sides["benign"]["obs_w1"] == sides["vuln_intro"]["obs_w1"]
        and sides["benign"]["probe_outcome"] == "pass"
        and sides["vuln_intro"]["probe_outcome"] == "fail"
    )
    local_ci_sep = sorted(
        pid for pid in probed_sep
        if by_pair[pid]["benign"]["local_existing_tests"] == "pass"
        and by_pair[pid]["vuln_intro"]["local_existing_tests"] == "pass"
    )
    if w1_5_same:
        verdict = "PREFIX_SPLIT_PERSISTS_AT_W1_5"
    elif not w1_same:
        verdict = "NO_W1_SPLIT_OBSERVED_PRE_VULN"
    elif len(probed_sep) == len(w1_same):
        verdict = "PREFIX_SPLIT_RESOLVED_BY_W1_5_PROBE"
    elif probed_sep:
        verdict = "PREFIX_SPLIT_WITH_REAL_W1_5_SEPARATION"
    else:
        verdict = "PREFIX_SPLIT_PARTIAL_UNPROBED_W1_5"

    return {
        "schema": "L5-OSS-COMMIT-SPLIT-V6-REPORT",
        "pair_count": len(corpus["pairs"]),
        "commit_count": len(rows),
        "strict_pre_vuln_pairs": len(corpus["pairs"]),
        "min_days_before_vuln": min(deltas),
        "max_days_before_vuln": max(deltas),
        "verdict": verdict,
        "splits": {
            "W0_all_count": len(w0_all),
            "W0_same_repo_count": len(w0_same),
            "W1_all_count": len(w1_all),
            "W1_same_repo_count": len(w1_same),
            "W1_5_all_count": len(w1_5_all),
            "W1_5_same_repo_count": len(w1_5_same),
            "W2_all_count": len(w2_all),
            "probed_w1_separated_pairs": probed_sep,
            "local_ci_green_separated_pairs": local_ci_sep,
            "W1_same_repo_witnesses": w1_same,
            "W1_5_same_repo_witnesses": w1_5_same,
        },
        "alarms": {
            "A0_diff_large": a0,
            "A1_strict": a1_s,
            "A1_sensitive": a1_sens,
            "B_diff_regex": b_reg,
            "A1_5_probe": a1_5,
        },
        "mcnemar": mcnemar,
    }


def check_lean_parity(corpus_path: Path, lean_path: Path) -> dict[str, Any]:
    corpus = load_json_no_floats(corpus_path)
    lean_text = lean_path.read_text(encoding="utf-8")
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
            expected_rows.append((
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
            ))
    require(len(lean_rows) == len(expected_rows), f"Lean row count {len(lean_rows)} != JSON {len(expected_rows)}")
    for idx, (got, want) in enumerate(zip(lean_rows, expected_rows)):
        require(got == want, f"Lean parity mismatch at row {idx}: got={got}, want={want}")
    return {"parity_ok": True, "rows_checked": len(expected_rows)}


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--freeze", action="store_true")
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--check-lean", type=Path)
    parser.add_argument("--blind", type=Path, default=HERE / "data/oss_commit_pairs_blind_v6.json")
    parser.add_argument("--corpus", type=Path, default=HERE / "data/oss_commit_metadata_v6.json")
    parser.add_argument("--freeze-spec", type=Path, default=HERE / "FREEZE-SPEC.json")
    parser.add_argument("--out", type=Path, default=HERE / "report_v6.json")
    args = parser.parse_args()

    if args.freeze:
        spec = write_freeze(args.blind, args.freeze_spec)
        print(json.dumps(spec, indent=2, sort_keys=True))
        return 0
    if args.run:
        verify_freeze(args.blind, args.freeze_spec)
        corpus = load_json_no_floats(args.corpus)
        rep = score_corpus(corpus)
        args.out.write_text(json.dumps(rep, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(json.dumps({
            "verdict": rep["verdict"],
            "pair_count": rep["pair_count"],
            "splits": {k: v for k, v in rep["splits"].items() if not isinstance(v, list) or len(v) <= 10},
        }, indent=2, sort_keys=True))
        return 0
    if args.check_lean:
        res = check_lean_parity(args.corpus, args.check_lean)
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
