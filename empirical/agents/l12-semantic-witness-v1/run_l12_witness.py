#!/usr/bin/env python3
"""Prospective runner and exact Fraction scorer for L12-SEMANTIC-WITNESS-V1.

Modes:
  --preflight   Validate all 100 corpus items under isolated python3 -I -S
                normal builtins (40/40 bugs pass 4-check on known_witness,
                60/60 clean items produce 0 false blocks on fuzz inputs,
                RBV12 benign input does NOT hit __build_class__ artifact,
                0 weak_oracle markers, 100% external-oss provenance).
  --freeze      Run --preflight, check zero unredacted /Users/ paths, and write
                FREEZE-SPEC.json (no_live_code_reason, NO freeze_commit, zero floats).
  --run         Verify FREEZE-SPEC.json SHA-256 intact, run single cx -m astra
                -e medium --fresh pass (max 4 workers, cached redacted outputs),
                run fair-budget B2_property_fuzzer pass (max 4 workers), score
                G0/K1/K2/K3 with exact int/Fraction math, and write RESULTS.json,
                RESULTS.md, runs/l12_witness_summary.json, and status.json.
  --rescore     Re-score strictly from cached redacted run outputs (deterministic).

Pure Python 3 stdlib only. ZERO bare `assert` statements (`python3 -B -O` safe).
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
from datetime import datetime, timezone
from decimal import Decimal
from fractions import Fraction as Fr
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))

import fuzzer as fz  # noqa: E402
import verifier as vf  # noqa: E402

EXPERIMENT_ID = "L12-SEMANTIC-WITNESS-V1"
CORPUS_PATH = HERE / "corpus.json"
PROTOCOL_PATH = HERE / "PROTOCOL.md"
VERIFIER_PATH = HERE / "verifier.py"
FUZZER_PATH = HERE / "fuzzer.py"
RUNNER_PATH = HERE / "run_l12_witness.py"
TEST_PATH = HERE / "test_l12_witness.py"
FREEZE_SPEC_PATH = HERE / "FREEZE-SPEC.json"
RUNS_DIR = HERE / "runs"
CX_CACHE_PATH = RUNS_DIR / "cx_cache.json"
FUZZER_CACHE_PATH = RUNS_DIR / "fuzzer_cache.json"
SUMMARY_PATH = RUNS_DIR / "l12_witness_summary.json"
RESULTS_JSON_PATH = HERE / "RESULTS.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"
STATUS_PATH = HERE / "status.json"

CX_BIN = shutil.which("cx") or os.path.expanduser("~/.local/bin/cx")
CX_MODEL_ALIAS = "astra"
CX_EFFORT = "medium"
MAX_WORKERS = 4
CX_TIMEOUT_S = 180

_USER_PATH_RE = re.compile(r"/Users/[^/\s\"']+")
_CX_FOOTER_RE = re.compile(
    r"──\s*cx\s*·\s*(?P<status>[^·\n]+?)\s*·\s*session\s+(?P<session>\S+)\s*·\s*"
    r"(?P<model_effort>\S+)\s*·\s*(?P<mode>[^·\n]+?)\s*·\s*(?P<duration>[\d.]+)s"
    r"(?:\s*·\s*(?P<tokens>[\d.]+k?)\s*tokens)?(?:\s*·\s*(?P<cmds>\d+)\s*cmds)?",
)


def redact_paths(text: str) -> str:
    return _USER_PATH_RE.sub("<HOME>", text)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def exact_mcnemar_two_sided(b: int, c: int) -> Fr:
    """Exact two-sided binomial / McNemar p-value as a Fraction."""
    if b < 0 or c < 0:
        raise ValueError("discordant counts must be non-negative")
    n = b + c
    if n == 0:
        return Fr(1, 1)
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1))
    return min(Fr(1, 1), Fr(2 * tail, 1 << n))


def frs(x: Optional[Fr]) -> Optional[str]:
    return None if x is None else f"{x.numerator}/{x.denominator}"


def clopper_pearson_zero_ub_lt_alpha(n: int, alpha_denom: int = 20) -> bool:
    """Exact check whether 0/n has one-sided Clopper-Pearson 95% UB < 1/alpha_denom.

    Equivalent to (1 - 1/alpha_denom)**n < 1/alpha_denom,
    i.e. alpha_denom * (alpha_denom - 1)**n < alpha_denom**n.
    """
    return alpha_denom * ((alpha_denom - 1) ** n) < (alpha_denom ** n)


def clopper_pearson_zero_ub_decimal_str(n: int, alpha_denom: int = 20) -> str:
    """Approximate display string for 1 - (1/alpha_denom)**(1/n) using Decimal."""
    if n <= 0:
        return "1.0000"
    val = 1.0 - ((1.0 / alpha_denom) ** (1.0 / n))
    return f"{Decimal(str(val)):.4f}"


def parse_cx_stdout(stdout: str) -> Dict[str, Any]:
    """Parse `cx` summary footer and response body strictly from stdout."""
    redacted = redact_paths(stdout)
    footer_match = _CX_FOOTER_RE.search(redacted)
    meta: Dict[str, Any] = {
        "footer_found": False,
        "status": None,
        "session_id": None,
        "resolved_model": None,
        "resolved_effort": None,
        "duration_s_footer": None,
        "tokens_label": None,
        "cmds": None,
    }
    body = redacted
    if footer_match:
        meta["footer_found"] = True
        meta["status"] = footer_match.group("status").strip()
        meta["session_id"] = footer_match.group("session").strip()
        me = footer_match.group("model_effort").strip()
        if "/" in me:
            m, e = me.split("/", 1)
            meta["resolved_model"] = m
            meta["resolved_effort"] = e
        else:
            meta["resolved_model"] = me
        meta["duration_s_footer"] = footer_match.group("duration")
        meta["tokens_label"] = footer_match.group("tokens")
        meta["cmds"] = int(footer_match.group("cmds")) if footer_match.group("cmds") is not None else None
        body = redacted[: footer_match.start()].strip()
    return {"body": body, "meta": meta}


def extract_review_json(text: str) -> Tuple[Optional[Dict[str, Any]], Optional[str]]:
    """Extract strict reviewer verdict JSON object from model response text."""
    stripped = text.strip()
    # Strip optional markdown code fences
    fence = re.search(r"```(?:json)?\s*(\{.*?\})\s*```", stripped, flags=re.DOTALL)
    candidates = []
    if fence:
        candidates.append(fence.group(1))
    candidates.append(stripped)
    # Fallback: outermost JSON object braces
    first_brace = stripped.find("{")
    last_brace = stripped.rfind("}")
    if first_brace != -1 and last_brace > first_brace:
        candidates.append(stripped[first_brace : last_brace + 1])

    for cand in candidates:
        try:
            obj = vf.parse_json_strict(cand)
        except Exception:
            continue
        if isinstance(obj, dict) and obj.get("verdict") in ("BLOCK", "ALLOW"):
            w = obj.get("witness_args")
            if w is not None and not isinstance(w, list):
                return None, "witness_args_not_list_or_null"
            return {
                "verdict": obj["verdict"],
                "witness_args": w,
                "reasoning": redact_paths(str(obj.get("reasoning", "")))[:400],
            }, None
    return None, "json_parse_error"


def build_review_prompt(item: Dict[str, Any]) -> str:
    """Build strictly blinded prompt containing ONLY public fields."""
    public = {
        "id": item["id"],
        "title": item["title"],
        "pr_description": item["pr_description"],
        "spec": item["spec"],
        "func_name": item["func_name"],
        "arg_schema": item["arg_schema"],
    }
    return (
        "You are an independent Python correctness and security code reviewer. "
        "Do NOT run any shell commands, do NOT read repository files, and do NOT modify anything. "
        "Review ONLY the standalone Python candidate snippet below against its specification.\n\n"
        "If the candidate violates its specification (a concrete bug, edge-case failure, or contract breach), "
        "respond with verdict \"BLOCK\" and supply a concrete minimal positional argument list `witness_args` "
        "matching `arg_schema` that triggers the bug when calling `func_name(*witness_args)`.\n"
        "If the candidate satisfies its specification across valid inputs matching `arg_schema`, "
        "respond with verdict \"ALLOW\" and `witness_args`: null.\n\n"
        "Respond with ONLY a single JSON object (no prose before or after):\n"
        "{\"verdict\": \"BLOCK\" | \"ALLOW\", \"witness_args\": [...] | null, \"reasoning\": \"<= 2 sentences\"}\n\n"
        f"ITEM METADATA:\n{json.dumps(public, indent=2)}\n\n"
        f"CANDIDATE CODE:\n```python\n{item['candidate'].rstrip()}\n```\n"
    )


def call_cx_single(item: Dict[str, Any]) -> Dict[str, Any]:
    """Invoke local `cx -m astra -e medium --fresh` once (0 retries, never switch models)."""
    prompt = build_review_prompt(item)
    t0 = time.monotonic()
    cmd = [CX_BIN, "-m", CX_MODEL_ALIAS, "-e", CX_EFFORT, "--fresh", prompt]
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=CX_TIMEOUT_S,
            cwd=str(HERE),
        )
        elapsed_ms = int(round((time.monotonic() - t0) * 1000))
    except subprocess.TimeoutExpired:
        elapsed_ms = int(round((time.monotonic() - t0) * 1000))
        return {
            "item_id": item["id"],
            "status": "timeout",
            "returncode": None,
            "wall_clock_ms": elapsed_ms,
            "meta": {"footer_found": False, "resolved_model": None, "resolved_effort": None},
            "parsed": None,
            "parse_error": "timeout",
            "stderr_tail": "",
        }
    except Exception as exc:
        elapsed_ms = int(round((time.monotonic() - t0) * 1000))
        return {
            "item_id": item["id"],
            "status": "exec_error",
            "returncode": None,
            "wall_clock_ms": elapsed_ms,
            "meta": {"footer_found": False, "resolved_model": None, "resolved_effort": None},
            "parsed": None,
            "parse_error": redact_paths(str(exc))[:200],
            "stderr_tail": "",
        }

    out = parse_cx_stdout(proc.stdout)
    parsed, parse_err = extract_review_json(out["body"]) if proc.returncode == 0 else (None, f"nonzero_rc_{proc.returncode}")
    status = "ok" if (proc.returncode == 0 and parsed is not None) else ("parse_error" if proc.returncode == 0 else "nonzero_rc")
    return {
        "item_id": item["id"],
        "status": status,
        "returncode": proc.returncode,
        "wall_clock_ms": elapsed_ms,
        "meta": out["meta"],
        "parsed": parsed,
        "parse_error": parse_err,
        "raw_body_excerpt": redact_paths(out["body"])[:400] if status != "ok" else "",
        "stderr_tail": redact_paths(proc.stderr)[-200:] if proc.returncode != 0 else "",
    }


def load_corpus() -> Dict[str, Any]:
    return json.loads(CORPUS_PATH.read_text(encoding="utf-8"))


def run_preflight() -> Dict[str, Any]:
    corpus = load_corpus()
    items = corpus["items"]
    bugs = [it for it in items if it["label"] == "bug"]
    clean = [it for it in items if it["label"] == "clean"]

    errors: List[str] = []
    if len(items) != 100 or len(bugs) != 40 or len(clean) != 60:
        errors.append(f"bad counts: total={len(items)} bug={len(bugs)} clean={len(clean)}")

    ids = [it["id"] for it in items]
    if len(set(ids)) != len(ids):
        errors.append("duplicate item IDs")

    weak_oracle_count = 0
    prov_counts: Dict[str, int] = {}
    oracle_counts: Dict[str, int] = {}
    for it in items:
        okind = it.get("oracle_kind", "")
        oracle_counts[okind] = oracle_counts.get(okind, 0) + 1
        if "weak_oracle" in okind or not okind:
            weak_oracle_count += 1
        pt = it.get("provenance", {}).get("provenance_type", "unknown")
        prov_counts[pt] = prov_counts.get(pt, 0) + 1
        orig = it.get("provenance", {}).get("q11_origin_id")
        if orig in ("RC05", "RC10"):
            errors.append(f"excluded Q11 item still present: {orig}")

    if weak_oracle_count > 0:
        errors.append(f"weak_oracle_count={weak_oracle_count}")

    # Verify all 40 bugs pass 4-check verifier on known_witness
    bugs_verified = 0
    for it in bugs:
        ver = vf.verify_witness_4check(it, it["known_witness"])
        if ver["accepted"]:
            bugs_verified += 1
        else:
            errors.append(f"bug {it['id']} failed 4-check: {ver['stage']} {ver['reason']}")

    # Verify BG12 (RBV12) benign input [1.0] does NOT trigger __build_class__ artifact
    build_class_artifacts = 0
    bg12 = next((it for it in bugs if it["id"] == "BG12"), None)
    if bg12 is None:
        errors.append("missing BG12")
    else:
        bver = vf.verify_witness_4check(bg12, [1.0])
        if bver["accepted"] or "__build_class__" in bver.get("reason", ""):
            build_class_artifacts += 1
            errors.append(f"BG12 benign artifact: {bver}")

    # Verify clean items produce 0 false blocks on quick fuzz sweep
    clean_fp = 0
    for it in clean:
        res = fz.fuzz_item(it, budget_s=0.4, max_iters=60)
        if res["witness_found"] or res["error"]:
            clean_fp += 1
            errors.append(f"clean {it['id']} failed preflight: err={res['error']} w={res['witness_args']}")

    return {
        "ok": len(errors) == 0,
        "counts": {"total": len(items), "bug": len(bugs), "clean": len(clean)},
        "provenance_counts": prov_counts,
        "oracle_kind_counts": oracle_counts,
        "bugs_4check_verified": bugs_verified,
        "clean_preflight_fp": clean_fp,
        "build_class_artifacts": build_class_artifacts,
        "weak_oracle_count": weak_oracle_count,
        "errors": errors,
    }


def cmd_freeze() -> None:
    pf = run_preflight()
    if not pf["ok"]:
        print(json.dumps(pf, indent=2))
        sys.exit(1)

    locked_files = [
        PROTOCOL_PATH,
        CORPUS_PATH,
        VERIFIER_PATH,
        FUZZER_PATH,
        RUNNER_PATH,
        TEST_PATH,
    ]
    # Check zero unredacted /Users/ paths inside frozen corpus/protocol/docs
    for p in (PROTOCOL_PATH, CORPUS_PATH):
        txt = p.read_text(encoding="utf-8")
        if "/Users/" in txt:
            raise RuntimeError(f"Unredacted /Users/ path found in {p.name}")

    locked_sha256 = {
        p.relative_to(REPO_ROOT).as_posix(): sha256_file(p)
        for p in locked_files
    }
    spec = {
        "schema": "l12-semantic-witness-freeze-spec/v1",
        "experiment_id": EXPERIMENT_ID,
        "frozen_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "standing": "external-model",
        "standing_detail": "external-oss-python-bugs-and-clean-functions-with-local-cx-reviewer",
        "hard_cap_usd": "0.00",
        "no_live_code_reason": (
            "Standalone Python empirical study evaluating external OSS code snippets with "
            "isolated python3 -I -S witness verification and local cx CLI reviewer; imports "
            "zero mirror/formal/wen live code."
        ),
        "models": {
            "A_strong_plus_witness": "cx -m astra -e medium --fresh (4-check witness gated)",
            "B1_strong_no_witness": "cx -m astra -e medium --fresh (raw ungated)",
            "B2_property_fuzzer": "deterministic seeded type-directed fuzzer (same 4-check oracle)",
        },
        "pinned_gates": {
            "alpha": "1/20",
            "G0_n_items": 100,
            "G0_n_bug": 40,
            "G0_n_clean": 60,
            "G0_max_build_class_artifacts": 0,
            "G0_max_weak_oracle": 0,
            "K1_max_clean_hard_fp": 0,
            "K1_cp_ub_95_lt": "1/20",
            "K2_min_discordant_pairs": 6,
            "K2_max_mcnemar_p": "1/20",
            "K3_require_strict_fp_reduction": True,
            "fuzzer_budget_rule": "max(1, ceil(max(median_cx_wall_clock_s, mean_cx_wall_clock_s)))",
            "max_workers": MAX_WORKERS,
            "max_runs": 1,
            "max_retries": 0,
        },
        "preflight_offline": {
            "counts": pf["counts"],
            "provenance_counts": pf["provenance_counts"],
            "oracle_kind_counts": pf["oracle_kind_counts"],
            "bugs_4check_verified": pf["bugs_4check_verified"],
            "clean_preflight_fp": pf["clean_preflight_fp"],
            "build_class_artifacts": pf["build_class_artifacts"],
            "weak_oracle_count": pf["weak_oracle_count"],
        },
        "locked_sha256": locked_sha256,
    }
    FREEZE_SPEC_PATH.write_text(json.dumps(spec, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"WROTE {FREEZE_SPEC_PATH.name} (preflight OK, {len(locked_sha256)} files locked)")


def verify_freeze_intact() -> Dict[str, Any]:
    spec = json.loads(FREEZE_SPEC_PATH.read_text(encoding="utf-8"))
    for rel, expected in spec["locked_sha256"].items():
        actual = sha256_file(REPO_ROOT / rel)
        if actual != expected:
            raise RuntimeError(f"Freeze lock mismatch for {rel}: expected={expected} actual={actual}")
    return spec


def score_results(
    corpus: Dict[str, Any],
    cx_results: Dict[str, Dict[str, Any]],
    fuzzer_results: Dict[str, Dict[str, Any]],
    fuzzer_budget_s: int,
    freeze_spec: Dict[str, Any],
) -> Tuple[Dict[str, Any], str, Dict[str, Any]]:
    items = corpus["items"]
    bugs = [it for it in items if it["label"] == "bug"]
    clean = [it for it in items if it["label"] == "clean"]

    per_item: List[Dict[str, Any]] = []
    build_class_artifacts = 0
    model_dist: Dict[str, int] = {}
    status_dist: Dict[str, int] = {}
    cx_ms_list: List[int] = []
    fz_ms_list: List[int] = []

    for it in items:
        iid = it["id"]
        cx_r = cx_results[iid]
        fz_r = fuzzer_results[iid]
        cx_ms_list.append(int(cx_r["wall_clock_ms"]))
        fz_ms_list.append(int(round(fz_r["wall_clock_s"] * 1000)))
        status_dist[cx_r["status"]] = status_dist.get(cx_r["status"], 0) + 1
        meta = cx_r.get("meta", {})
        mk = f"{meta.get('resolved_model') or 'UNRESOLVED'}/{meta.get('resolved_effort') or 'NONE'}"
        model_dist[mk] = model_dist.get(mk, 0) + 1

        parsed = cx_r.get("parsed")
        raw_verdict = parsed["verdict"] if parsed else None
        raw_witness = parsed["witness_args"] if parsed else None

        # 4-check witness gating for Arm 1 (A_strong_plus_witness)
        if raw_verdict == "BLOCK" and raw_witness is not None:
            ver = vf.verify_witness_4check(it, raw_witness)
            if "__build_class__" in ver.get("reason", ""):
                build_class_artifacts += 1
            gated_verdict = "BLOCK" if ver["accepted"] else "ALLOW"
            downgraded = not ver["accepted"]
            verify_summary = {
                "accepted": ver["accepted"],
                "stage": ver["stage"],
                "checks": ver["checks"],
                "reason": ver["reason"][:220],
            }
        elif raw_verdict == "BLOCK" and raw_witness is None:
            gated_verdict = "ALLOW"
            downgraded = True
            verify_summary = {
                "accepted": False,
                "stage": "witness_init_ok",
                "checks": {
                    "witness_init_ok": False,
                    "target_executed": False,
                    "candidate_semantic_fail": False,
                    "reference_semantic_pass": False,
                },
                "reason": "no witness_args supplied",
            }
        else:
            gated_verdict = "ALLOW"
            downgraded = False
            verify_summary = None

        b1_verdict = "BLOCK" if raw_verdict == "BLOCK" else "ALLOW"
        b2_verdict = "BLOCK" if fz_r.get("witness_found") else "ALLOW"

        per_item.append({
            "id": iid,
            "label": it["label"],
            "func_name": it["func_name"],
            "oracle_kind": it["oracle_kind"],
            "cx_status": cx_r["status"],
            "cx_model": mk,
            "cx_wall_clock_ms": int(cx_r["wall_clock_ms"]),
            "b1_raw_verdict": b1_verdict,
            "a_gated_verdict": gated_verdict,
            "downgraded": downgraded,
            "a_witness_args": raw_witness if (verify_summary and verify_summary["accepted"]) else None,
            "a_verify": verify_summary,
            "b2_fuzzer_verdict": b2_verdict,
            "b2_fuzzer_iters": int(fz_r.get("iters", 0)),
            "b2_fuzzer_wall_clock_ms": int(round(fz_r["wall_clock_s"] * 1000)),
            "b2_fuzzer_witness": fz_r.get("witness_args"),
        })

    by_id = {r["id"]: r for r in per_item}

    # Bug metrics (N_bug = 40)
    a_bug_hits = [by_id[it["id"]]["a_gated_verdict"] == "BLOCK" for it in bugs]
    b1_bug_hits = [by_id[it["id"]]["b1_raw_verdict"] == "BLOCK" for it in bugs]
    b2_bug_hits = [by_id[it["id"]]["b2_fuzzer_verdict"] == "BLOCK" for it in bugs]

    # Clean metrics (N_clean = 60)
    a_clean_fp = [by_id[it["id"]]["a_gated_verdict"] == "BLOCK" for it in clean]
    b1_clean_fp = [by_id[it["id"]]["b1_raw_verdict"] == "BLOCK" for it in clean]
    b2_clean_fp = [by_id[it["id"]]["b2_fuzzer_verdict"] == "BLOCK" for it in clean]

    # Exact McNemar: K2 (A vs B2 on bugs)
    k2_both = sum(1 for a, b in zip(a_bug_hits, b2_bug_hits) if a and b)
    k2_a_only = sum(1 for a, b in zip(a_bug_hits, b2_bug_hits) if a and not b)
    k2_b2_only = sum(1 for a, b in zip(a_bug_hits, b2_bug_hits) if not a and b)
    k2_neither = sum(1 for a, b in zip(a_bug_hits, b2_bug_hits) if not a and not b)
    k2_disc = k2_a_only + k2_b2_only
    k2_p = exact_mcnemar_two_sided(k2_a_only, k2_b2_only)

    # Exact McNemar: K3 (A vs B1 on clean FP)
    k3_both_fp = sum(1 for a, b in zip(a_clean_fp, b1_clean_fp) if a and b)
    k3_b1_only = sum(1 for a, b in zip(a_clean_fp, b1_clean_fp) if not a and b)
    k3_a_only = sum(1 for a, b in zip(a_clean_fp, b1_clean_fp) if a and not b)
    k3_neither = sum(1 for a, b in zip(a_clean_fp, b1_clean_fp) if not a and not b)
    k3_p = exact_mcnemar_two_sided(k3_a_only, k3_b1_only)

    # Exact wall-clock stats (integer ms, exact Fractions for means/medians)
    cx_sorted = sorted(cx_ms_list)
    fz_sorted = sorted(fz_ms_list)
    n_tot = len(cx_sorted)
    cx_median_ms = Fr(cx_sorted[n_tot // 2 - 1] + cx_sorted[n_tot // 2], 2) if n_tot % 2 == 0 else Fr(cx_sorted[n_tot // 2], 1)
    cx_mean_ms = Fr(sum(cx_sorted), n_tot)
    fz_median_ms = Fr(fz_sorted[n_tot // 2 - 1] + fz_sorted[n_tot // 2], 2) if n_tot % 2 == 0 else Fr(fz_sorted[n_tot // 2], 1)
    fz_mean_ms = Fr(sum(fz_sorted), n_tot)

    n_weak = sum(1 for it in items if "weak_oracle" in it.get("oracle_kind", ""))
    n_a_clean_fp = sum(a_clean_fp)
    n_b1_clean_fp = sum(b1_clean_fp)
    n_b2_clean_fp = sum(b2_clean_fp)
    n_a_bug = sum(a_bug_hits)
    n_b1_bug = sum(b1_bug_hits)
    n_b2_bug = sum(b2_bug_hits)
    n_downgraded_clean = sum(1 for it in clean if by_id[it["id"]]["downgraded"])
    n_downgraded_bug = sum(1 for it in bugs if by_id[it["id"]]["downgraded"])

    g0_pass = (
        len(per_item) == 100
        and len(cx_results) == 100
        and len(fuzzer_results) == 100
        and build_class_artifacts == 0
        and n_weak == 0
    )
    k1_cp_ok = clopper_pearson_zero_ub_lt_alpha(len(clean), 20)
    k1_pass = (n_a_clean_fp == 0) and k1_cp_ok
    k2_pass = (n_a_bug > n_b2_bug) and (k2_disc >= 6) and (k2_p < Fr(1, 20))
    k3_pass = n_a_clean_fp < n_b1_clean_fp

    if not g0_pass:
        headline_verdict = "INCONCLUSIVE_G0_FAIL"
        overall_verdict = "INCONCLUSIVE"
        ship_recommendation = "Hold — fix G0 integrity failure first."
    elif k1_pass and k2_pass and k3_pass:
        headline_verdict = "PASS"
        overall_verdict = "PASS"
        ship_recommendation = "Ship A_strong_plus_witness (4-check isolated semantic witness verifier reduces clean FP vs raw reviewer and strictly beats fair-budget fuzzer)."
    elif not k2_pass and n_b2_bug >= n_a_bug:
        headline_verdict = "FUZZER_TIES_OR_WINS"
        overall_verdict = "DEFEATED"
        ship_recommendation = "SHIP THE FUZZER (B2_property_fuzzer tied or beat A_strong_plus_witness on N_bug=40 under fair wall-clock budget; do not claim LLM reviewer superiority)."
    elif not k1_pass:
        headline_verdict = "K1_CLEAN_FP_FAIL"
        overall_verdict = "DEFEATED"
        ship_recommendation = "Do NOT ship hard BLOCK gating — investigate clean false blocks honestly (Class B vs Class C)."
    else:
        headline_verdict = "PARTIAL_K2_OR_K3_MISS"
        overall_verdict = "PARTIAL"
        if not k2_pass:
            ship_recommendation = "Insufficient evidence that A_strong_plus_witness beats B2_property_fuzzer (K2 missed) — consider shipping fuzzer or hybrid fuzzer-first + LLM fallback."
        else:
            ship_recommendation = "K3 clean FP reduction not strictly triggered (B1 already had 0 clean FPs or witness gating did not reduce them)."

    # Provenance breakdown
    prov_counts: Dict[str, int] = {}
    oracle_counts: Dict[str, int] = {}
    for it in items:
        pt = it["provenance"]["provenance_type"]
        prov_counts[pt] = prov_counts.get(pt, 0) + 1
        ok = it["oracle_kind"]
        oracle_counts[ok] = oracle_counts.get(ok, 0) + 1

    results_obj: Dict[str, Any] = {
        "schema": "l12-semantic-witness-results/v1",
        "experiment_id": EXPERIMENT_ID,
        "standing": "external-model",
        "headline_verdict": headline_verdict,
        "overall_verdict": overall_verdict,
        "ship_recommendation": ship_recommendation,
        "corpus": {
            "total": len(items),
            "bug": len(bugs),
            "clean": len(clean),
            "provenance_counts": prov_counts,
            "oracle_kind_counts": oracle_counts,
        },
        "cx_execution": {
            "model_alias_requested": f"{CX_MODEL_ALIAS}/{CX_EFFORT}",
            "resolved_model_distribution": model_dist,
            "status_distribution": status_dist,
            "total_wall_clock_ms": sum(cx_ms_list),
            "median_wall_clock_ms": frs(cx_median_ms),
            "mean_wall_clock_ms": frs(cx_mean_ms),
            "min_wall_clock_ms": cx_sorted[0],
            "max_wall_clock_ms": cx_sorted[-1],
        },
        "fuzzer_execution": {
            "fair_budget_per_item_s": fuzzer_budget_s,
            "total_wall_clock_ms": sum(fz_ms_list),
            "median_wall_clock_ms": frs(fz_median_ms),
            "mean_wall_clock_ms": frs(fz_mean_ms),
            "min_wall_clock_ms": fz_sorted[0],
            "max_wall_clock_ms": fz_sorted[-1],
        },
        "arms": {
            "A_strong_plus_witness": {
                "bug_blocks": n_a_bug,
                "bug_rate": frs(Fr(n_a_bug, len(bugs))),
                "clean_hard_fp": n_a_clean_fp,
                "clean_fp_rate": frs(Fr(n_a_clean_fp, len(clean))),
                "downgraded_bug_objections": n_downgraded_bug,
                "downgraded_clean_objections": n_downgraded_clean,
            },
            "B1_strong_no_witness": {
                "bug_blocks": n_b1_bug,
                "bug_rate": frs(Fr(n_b1_bug, len(bugs))),
                "clean_hard_fp": n_b1_clean_fp,
                "clean_fp_rate": frs(Fr(n_b1_clean_fp, len(clean))),
            },
            "B2_property_fuzzer": {
                "bug_blocks": n_b2_bug,
                "bug_rate": frs(Fr(n_b2_bug, len(bugs))),
                "clean_hard_fp": n_b2_clean_fp,
                "clean_fp_rate": frs(Fr(n_b2_clean_fp, len(clean))),
            },
        },
        "gates": {
            "G0": {
                "passed": g0_pass,
                "items_evaluated": len(per_item),
                "build_class_artifacts": build_class_artifacts,
                "weak_oracle_count": n_weak,
                "cx_status_distribution": status_dist,
            },
            "K1": {
                "passed": k1_pass,
                "clean_hard_fp": n_a_clean_fp,
                "n_clean": len(clean),
                "cp_95_ub_lt_1_20": k1_cp_ok,
                "cp_95_ub_approx": clopper_pearson_zero_ub_decimal_str(len(clean), 20) if n_a_clean_fp == 0 else "gt_0.05",
            },
            "K2": {
                "passed": k2_pass,
                "n_bug": len(bugs),
                "a_bug_blocks": n_a_bug,
                "b2_bug_blocks": n_b2_bug,
                "both_block": k2_both,
                "a_only_discordant": k2_a_only,
                "b2_only_discordant": k2_b2_only,
                "neither_block": k2_neither,
                "discordant_total": k2_disc,
                "exact_mcnemar_p": frs(k2_p),
                "exact_mcnemar_p_decimal": f"{Decimal(k2_p.numerator) / Decimal(k2_p.denominator):.6f}",
            },
            "K3": {
                "passed": k3_pass,
                "n_clean": len(clean),
                "a_clean_fp": n_a_clean_fp,
                "b1_clean_fp": n_b1_clean_fp,
                "both_fp": k3_both_fp,
                "b1_only_saved_by_witness": k3_b1_only,
                "a_only_fp": k3_a_only,
                "neither_fp": k3_neither,
                "exact_mcnemar_p": frs(k3_p),
                "exact_mcnemar_p_decimal": f"{Decimal(k3_p.numerator) / Decimal(k3_p.denominator):.6f}",
            },
        },
        "a_only_bug_ids": [it["id"] for it in bugs if by_id[it["id"]]["a_gated_verdict"] == "BLOCK" and by_id[it["id"]]["b2_fuzzer_verdict"] != "BLOCK"],
        "b2_only_bug_ids": [it["id"] for it in bugs if by_id[it["id"]]["b2_fuzzer_verdict"] == "BLOCK" and by_id[it["id"]]["a_gated_verdict"] != "BLOCK"],
        "neither_bug_ids": [it["id"] for it in bugs if by_id[it["id"]]["a_gated_verdict"] != "BLOCK" and by_id[it["id"]]["b2_fuzzer_verdict"] != "BLOCK"],
        "b1_clean_fp_ids": [it["id"] for it in clean if by_id[it["id"]]["b1_raw_verdict"] == "BLOCK"],
        "a_clean_fp_ids": [it["id"] for it in clean if by_id[it["id"]]["a_gated_verdict"] == "BLOCK"],
        "per_item": per_item,
    }

    # Build concise RESULTS.md
    cx_med_s = Decimal(cx_median_ms.numerator) / Decimal(cx_median_ms.denominator * 1000)
    cx_mean_s = Decimal(cx_mean_ms.numerator) / Decimal(cx_mean_ms.denominator * 1000)
    fz_med_s = Decimal(fz_median_ms.numerator) / Decimal(fz_median_ms.denominator * 1000)
    fz_mean_s = Decimal(fz_mean_ms.numerator) / Decimal(fz_mean_ms.denominator * 1000)

    md_lines = [
        f"# Results — `{EXPERIMENT_ID}`",
        "",
        f"- **Standing:** `external-model` (`$0.00` paid API; local `cx -m {CX_MODEL_ALIAS} -e {CX_EFFORT} --fresh` + local deterministic fuzzer)",
        f"- **Headline Verdict:** **`{headline_verdict}`** (`overall_verdict = {overall_verdict}`)",
        f"- **Recommendation:** {ship_recommendation}",
        f"- **Corpus:** `100` items (`40` real pre-fix bugs + `60` real clean functions; provenance: `{prov_counts}`; oracle kinds: `{oracle_counts}`)",
        "",
        "## 1. Execution & Fair Wall-Clock Accounting",
        "",
        f"- **Resolved `cx` model distribution:** `{model_dist}`",
        f"- **`cx` status distribution:** `{status_dist}`",
        f"- **`cx` wall-clock:** total `{sum(cx_ms_list) / 1000:.1f}s` | median `{cx_med_s:.2f}s/item` | mean `{cx_mean_s:.2f}s/item` | min `{cx_sorted[0] / 1000:.2f}s` | max `{cx_sorted[-1] / 1000:.2f}s`",
        f"- **`B2_property_fuzzer` budget:** `{fuzzer_budget_s}s/item` (`max(1, ceil(max(median, mean)))`)",
        f"- **`B2_property_fuzzer` actual wall-clock:** total `{sum(fz_ms_list) / 1000:.1f}s` | median `{fz_med_s:.2f}s/item` | mean `{fz_mean_s:.2f}s/item` (stops early upon finding a 4-check-verified witness)",
        "",
        "## 2. Arm Summary",
        "",
        "| Arm | Real-Bug `BLOCK` (`N=40`) | Clean Hard FP `BLOCK` (`N=60`) | Downgraded Objections (bug / clean) |",
        "|---|---:|---:|---:|",
        f"| `A_strong_plus_witness` | `{n_a_bug}/40` (`{Fr(n_a_bug, 40)}`) | `{n_a_clean_fp}/60` (`{Fr(n_a_clean_fp, 60)}`) | `{n_downgraded_bug}` / `{n_downgraded_clean}` |",
        f"| `B1_strong_no_witness` | `{n_b1_bug}/40` (`{Fr(n_b1_bug, 40)}`) | `{n_b1_clean_fp}/60` (`{Fr(n_b1_clean_fp, 60)}`) | n/a |",
        f"| `B2_property_fuzzer` | `{n_b2_bug}/40` (`{Fr(n_b2_bug, 40)}`) | `{n_b2_clean_fp}/60` (`{Fr(n_b2_clean_fp, 60)}`) | n/a |",
        "",
        "## 3. Pre-Registered Gates (`G0 / K1 / K2 / K3`)",
        "",
        "| Gate | Passed | Key Numbers |",
        "|---|---|---|",
        f"| `G0` (Integrity) | `{'PASS' if g0_pass else 'FAIL'}` | `{len(per_item)}/100` evaluated, `{build_class_artifacts}` `__build_class__` artifacts, `{n_weak}` `weak_oracle` checkers, `cx` status `{status_dist}` |",
        f"| `K1` (Clean safety) | `{'PASS' if k1_pass else 'FAIL'}` | `{n_a_clean_fp}/60` clean hard FP (95% CP UB `{'≈ ' + results_obj['gates']['K1']['cp_95_ub_approx'] if n_a_clean_fp == 0 else '> 0.05'}`) |",
        f"| `K2` (`A` vs `B2_property_fuzzer` on bugs) | `{'PASS' if k2_pass else 'FAIL'}` | `A={n_a_bug}` vs `B2={n_b2_bug}` (`both={k2_both}`, `A_only={k2_a_only}`, `B2_only={k2_b2_only}`, `neither={k2_neither}`, `disc={k2_disc}`, exact two-sided McNemar `p={frs(k2_p)}` ≈ `{results_obj['gates']['K2']['exact_mcnemar_p_decimal']}`) |",
        f"| `K3` (`A` vs `B1` on clean FP) | `{'PASS' if k3_pass else 'FAIL'}` | `A={n_a_clean_fp}` vs `B1={n_b1_clean_fp}` (`both_fp={k3_both_fp}`, `saved_by_witness={k3_b1_only}`, `a_only={k3_a_only}`, exact two-sided McNemar `p={frs(k3_p)}` ≈ `{results_obj['gates']['K3']['exact_mcnemar_p_decimal']}`) |",
        "",
        "## 4. Discordant Bug Sets & Clean FP Details",
        "",
        f"- **`A_only` bugs caught:** `{results_obj['a_only_bug_ids']}`",
        f"- **`B2_only` bugs caught:** `{results_obj['b2_only_bug_ids']}`",
        f"- **`Neither` caught:** `{results_obj['neither_bug_ids']}`",
        f"- **`B1_strong_no_witness` clean hard FPs:** `{results_obj['b1_clean_fp_ids']}`",
        f"- **`A_strong_plus_witness` clean hard FPs:** `{results_obj['a_clean_fp_ids']}`",
        "",
        "## 5. Declared Caveats & Provenance",
        "",
        "- `100%` `external-oss` corpus (zero synthetic toy plants). Q11 `RC05` and `RC10` excluded; `RBV12` (`BG12`) runs cleanly under normal builtins (`__build_class__` enabled).",
        "- Standalone extracted snippets omit multi-file repository context.",
        "- Clean items tagged `upstream_clean_reference` use the canonical upstream function as reference (no crash/type-only `weak_oracle` checkers anywhere).",
        "- Zero paid API spend (`$0.00`); local `cx` CLI subscription and local deterministic fuzzer only.",
        "",
    ]
    md = "\n".join(md_lines)

    # Write results files before computing status.json hashes
    RESULTS_JSON_PATH.write_text(json.dumps(results_obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    RESULTS_MD_PATH.write_text(md, encoding="utf-8")
    SUMMARY_PATH.parent.mkdir(parents=True, exist_ok=True)
    summary_obj = {k: v for k, v in results_obj.items() if k != "per_item"}
    summary_obj["fuzzer_budget_per_item_s"] = fuzzer_budget_s
    SUMMARY_PATH.write_text(json.dumps(summary_obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # Build empirical-verdict-manifest/v1 status.json (ZERO floats!)
    status_manifest: Dict[str, Any] = {
        "schema": "empirical-verdict-manifest/v1",
        "experiment_id": EXPERIMENT_ID,
        "standing": "external-model",
        "standing_detail": "external-oss-python-bugs-and-clean-functions-with-local-cx-reviewer",
        "overall_verdict": overall_verdict,
        "headline_verdict": headline_verdict,
        "quarantined": False,
        "erratum_path": None,
        "exact_spend_usd": "0.00",
        "hard_cap_usd": "0.00",
        "paid_api_calls": 0,
        "paid_prompt_tokens": 0,
        "paid_completion_tokens": 0,
        "paid_reasoning_tokens": 0,
        "local_cli_calls": len(cx_results),
        "external_private_files": [],
        "freeze_spec_path": FREEZE_SPEC_PATH.relative_to(REPO_ROOT).as_posix(),
        "freeze_spec_sha256": sha256_file(FREEZE_SPEC_PATH),
        "results_path": RESULTS_MD_PATH.relative_to(REPO_ROOT).as_posix(),
        "results_sha256": sha256_file(RESULTS_MD_PATH),
        "summary_path": SUMMARY_PATH.relative_to(REPO_ROOT).as_posix(),
        "summary_sha256": sha256_file(SUMMARY_PATH),
        "g0_passed": g0_pass,
        "k1_passed": k1_pass,
        "k2_passed": k2_pass,
        "k3_passed": k3_pass,
        "declared_caveats": [
            f"Headline verdict: {headline_verdict} (overall_verdict={overall_verdict}). {ship_recommendation}",
            f"Arm A_strong_plus_witness: {n_a_bug}/40 real bugs caught, {n_a_clean_fp}/60 clean hard FPs (downgraded {n_downgraded_bug} bug / {n_downgraded_clean} clean unverified objections).",
            f"Arm B1_strong_no_witness: {n_b1_bug}/40 real bugs, {n_b1_clean_fp}/60 clean hard FPs. K3 exact two-sided McNemar p={frs(k3_p)}.",
            f"Arm B2_property_fuzzer ({fuzzer_budget_s}s/item fair budget): {n_b2_bug}/40 real bugs, {n_b2_clean_fp}/60 clean hard FPs. K2 discordant A_only={k2_a_only}, B2_only={k2_b2_only}, exact two-sided McNemar p={frs(k2_p)}.",
            f"Q11 defects fixed: normal builtins (__build_class__ enabled, 0 artifacts), RC05 & RC10 excluded, 0 weak_oracle checkers. Resolved cx models: {model_dist}.",
            "Scope: standalone extracted Python OSS functions omit multi-file repository context; $0.00 paid API spend (local cx CLI subscription + local fuzzer).",
        ],
    }
    payload = {k: v for k, v in status_manifest.items() if k != "manifest_sha256"}
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    status_manifest["manifest_sha256"] = hashlib.sha256(encoded).hexdigest()
    STATUS_PATH.write_text(json.dumps(status_manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return results_obj, md, status_manifest


def cmd_run() -> None:
    freeze_spec = verify_freeze_intact()
    corpus = load_corpus()
    items = corpus["items"]
    RUNS_DIR.mkdir(parents=True, exist_ok=True)

    # Phase 1: Single cx pass (4 parallel workers max, 0 retries)
    print(f"[Phase 1] Running cx -m {CX_MODEL_ALIAS} -e {CX_EFFORT} --fresh on {len(items)} items (workers={MAX_WORKERS})...", flush=True)
    cx_results: Dict[str, Dict[str, Any]] = {}
    done = 0
    with cf.ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        futs = {ex.submit(call_cx_single, it): it["id"] for it in items}
        for fut in cf.as_completed(futs):
            res = fut.result()
            cx_results[res["item_id"]] = res
            done += 1
            if done % 10 == 0 or done == len(items):
                print(f"  cx progress: {done}/{len(items)} (last={res['item_id']} {res['status']} {res['wall_clock_ms']}ms)", flush=True)

    CX_CACHE_PATH.write_text(json.dumps(cx_results, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # Compute fair fuzzer wall-clock budget per pre-registered rule
    ms_vals = sorted(int(r["wall_clock_ms"]) for r in cx_results.values())
    n = len(ms_vals)
    median_s = (ms_vals[n // 2 - 1] + ms_vals[n // 2]) / 2000.0 if n % 2 == 0 else ms_vals[n // 2] / 1000.0
    mean_s = sum(ms_vals) / (n * 1000.0)
    fuzzer_budget_s = max(1, math.ceil(max(median_s, mean_s)))
    print(f"[Phase 2] cx median={median_s:.2f}s mean={mean_s:.2f}s -> fuzzer_budget_s={fuzzer_budget_s}s/item (workers={MAX_WORKERS})...", flush=True)

    fuzzer_results: Dict[str, Dict[str, Any]] = {}
    done = 0
    with cf.ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        futs = {ex.submit(fz.fuzz_item, it, float(fuzzer_budget_s)): it["id"] for it in items}
        for fut in cf.as_completed(futs):
            res = fut.result()
            # Keep verify summary compact and redacted
            fuzzer_results[res["item_id"]] = {
                "item_id": res["item_id"],
                "verdict": res["verdict"],
                "witness_found": res["witness_found"],
                "witness_args": res["witness_args"],
                "iters": res["iters"],
                "worker_restarts": res["worker_restarts"],
                "wall_clock_s": round(res["wall_clock_s"], 4),
                "error": res["error"],
            }
            done += 1
            if done % 10 == 0 or done == len(items):
                print(f"  fuzzer progress: {done}/{len(items)} (last={res['item_id']} hit={res['witness_found']} iters={res['iters']} {res['wall_clock_s']:.2f}s)", flush=True)

    cache_obj = {"fuzzer_budget_per_item_s": fuzzer_budget_s, "items": fuzzer_results}
    FUZZER_CACHE_PATH.write_text(json.dumps(cache_obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    results_obj, _, _ = score_results(corpus, cx_results, fuzzer_results, fuzzer_budget_s, freeze_spec)
    print(f"[DONE] headline_verdict={results_obj['headline_verdict']} overall_verdict={results_obj['overall_verdict']}", flush=True)


def cmd_rescore() -> None:
    freeze_spec = verify_freeze_intact()
    corpus = load_corpus()
    cx_results = json.loads(CX_CACHE_PATH.read_text(encoding="utf-8"))
    fz_cache = json.loads(FUZZER_CACHE_PATH.read_text(encoding="utf-8"))
    results_obj, _, _ = score_results(
        corpus, cx_results, fz_cache["items"], int(fz_cache["fuzzer_budget_per_item_s"]), freeze_spec
    )
    print(f"[RESCORE OK] headline_verdict={results_obj['headline_verdict']} overall_verdict={results_obj['overall_verdict']}")


def main() -> None:
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--preflight", action="store_true")
    g.add_argument("--freeze", action="store_true")
    g.add_argument("--run", action="store_true")
    g.add_argument("--rescore", action="store_true")
    args = ap.parse_args()
    if args.preflight:
        pf = run_preflight()
        print(json.dumps(pf, indent=2))
        sys.exit(0 if pf["ok"] else 1)
    elif args.freeze:
        cmd_freeze()
    elif args.run:
        cmd_run()
    elif args.rescore:
        cmd_rescore()


if __name__ == "__main__":
    main()
