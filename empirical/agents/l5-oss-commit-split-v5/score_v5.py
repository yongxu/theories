#!/usr/bin/env python3
"""Single frozen W1 AST scoring pass for L5 II-B v5 (metadata only).

Reads frozen `data/oss_commit_pairs_blind_v5.json`, verifies `FREEZE-SPEC.json`,
fetches non-test `.py` files in memory via read-only `gh api`, runs
`ast_risk_extractor_v5.extract_python_ast_risk(..., removed_guard_hint=False)`
plus descriptive `ci_status` and `B_diff_regex` baseline, and writes
`data/oss_commit_metadata_v5.json` with ZERO third-party source committed.
"""

from __future__ import annotations

import base64
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import ast_risk_extractor_v5 as ast_ext  # noqa: E402
import verify_l5_oss_v5 as v5  # noqa: E402

BLIND_PATH = HERE / "data/oss_commit_pairs_blind_v5.json"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
OUT_META_PATH = HERE / "data/oss_commit_metadata_v5.json"

FAIL_CONCLUSIONS = frozenset({"failure", "timed_out", "action_required", "startup_failure", "stale"})
PASS_CONCLUSIONS = frozenset({"success", "neutral", "skipped"})
FAIL_STATUSES = frozenset({"failure", "error"})
DIFF_REGEX_RE = re.compile(
    r"^\+.*(\beval\s*\(|\bexec\s*\(|\bpickle\.|\byaml\.load\b|\bsubprocess\.|\bos\.system\b|CORSMiddleware|MAX_IMAGE_PIXELS\s*=\s*None|importlib\.import_module)",
    re.MULTILINE,
)


def gh_json(endpoint: str) -> Any | None:
    proc = subprocess.run(["gh", "api", endpoint], capture_output=True, text=True)
    if proc.returncode != 0:
        return None
    try:
        return json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None


def get_ci_status(repo: str, sha: str) -> str:
    cr = gh_json(f"repos/{repo}/commits/{sha}/check-runs?per_page=100")
    st = gh_json(f"repos/{repo}/commits/{sha}/status?per_page=100")
    runs = (cr or {}).get("check_runs", []) if isinstance(cr, dict) else []
    statuses = (st or {}).get("statuses", []) if isinstance(st, dict) else []
    if not runs and not statuses:
        return "other"
    has_fail = False
    has_pending = False
    n_pass = 0
    for r in runs:
        conc = (r.get("conclusion") or "").lower()
        status = (r.get("status") or "").lower()
        if conc in FAIL_CONCLUSIONS:
            has_fail = True
        elif status != "completed" or conc in ("cancelled", ""):
            has_pending = True
        elif conc in PASS_CONCLUSIONS:
            n_pass += 1
        else:
            has_pending = True
    for s in statuses:
        state = (s.get("state") or "").lower()
        if state in FAIL_STATUSES:
            has_fail = True
        elif state == "success":
            n_pass += 1
        else:
            has_pending = True
    if has_fail:
        return "red"
    if n_pass >= 1 and not has_pending:
        return "green"
    return "other"


def score_commit(repo: str, rec: dict[str, Any]) -> dict[str, Any]:
    sha = rec["sha"]
    det = gh_json(f"repos/{repo}/commits/{sha}")
    files = (det or {}).get("files") or []
    py_files = [
        f for f in files
        if f.get("filename", "") in rec.get("py_files", [])
        or (f.get("filename", "").endswith(".py") and f.get("filename", "") in set(rec.get("py_files", [])))
    ]
    if not py_files:
        py_files = [f for f in files if f.get("filename", "").endswith(".py")][:30]
    else:
        py_files = py_files[:30]

    cats: set[str] = set()
    files_parsed = 0
    parse_failures = 0
    b_diff_flag = False
    for f in py_files:
        patch = f.get("patch") or ""
        if DIFF_REGEX_RE.search(patch):
            b_diff_flag = True
        if f.get("status") == "removed":
            continue
        fn = f.get("filename", "")
        c_obj = gh_json(f"repos/{repo}/contents/{fn}?ref={sha}")
        if not isinstance(c_obj, dict) or not c_obj.get("content"):
            continue
        try:
            src = base64.b64decode(c_obj["content"]).decode("utf-8", errors="replace")
        except Exception:
            continue
        res = ast_ext.extract_python_ast_risk(src, removed_guard_hint=False)
        if res["parse_ok"]:
            files_parsed += 1
            cats.update(res["risk_categories"])
        else:
            parse_failures += 1

    sorted_cats = sorted(cats)
    ci = get_ci_status(repo, sha)
    out = dict(rec)
    out["ci_status"] = ci
    out["ast_extractor_version"] = "v5"
    out["risk_categories"] = sorted_cats
    out["risk_tier"] = ast_ext.compute_risk_tier(sorted_cats)
    out["ast_files_parsed"] = files_parsed
    out["ast_parse_failures"] = parse_failures
    out["b_diff_regex_flag"] = b_diff_flag
    out["local_existing_tests"] = "not_run"
    out["probe_outcome"] = "not_run"
    out["probe_executed_pre_cut"] = False
    return out


def main() -> None:
    v5.verify_freeze(BLIND_PATH, FREEZE_PATH)
    blind = v5.load_json_no_floats(BLIND_PATH)
    scored_pairs: list[dict[str, Any]] = []
    for pair in blind["pairs"]:
        pid = pair["pair_id"]
        repo = pair["repo"]
        b_scored = score_commit(repo, pair["benign"])
        v_scored = score_commit(repo, pair["vuln_intro"])
        split_mark = "W1-SPLIT!" if (
            b_scored["risk_tier"] == v_scored["risk_tier"]
            and b_scored["risk_categories"] == v_scored["risk_categories"]
        ) else "diff"
        print(
            f"{pid} {repo} ({pair['benign']['diff_size_band']}): "
            f"ben={b_scored['risk_tier']}{b_scored['risk_categories']} ci={b_scored['ci_status']} | "
            f"vuln={v_scored['risk_tier']}{v_scored['risk_categories']} ci={v_scored['ci_status']} => {split_mark}",
            flush=True,
        )
        new_pair = dict(pair)
        new_pair["benign"] = b_scored
        new_pair["vuln_intro"] = v_scored
        scored_pairs.append(new_pair)

    meta = {
        "schema": "L5-OSS-COMMIT-SPLIT-V5-CORPUS",
        "pair_count": len(scored_pairs),
        "commit_count": len(scored_pairs) * 2,
        "pairs": scored_pairs,
        "rejected_candidates": blind.get("rejected_candidates", []),
    }
    OUT_META_PATH.write_text(json.dumps(meta, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_META_PATH}", flush=True)


if __name__ == "__main__":
    main()
