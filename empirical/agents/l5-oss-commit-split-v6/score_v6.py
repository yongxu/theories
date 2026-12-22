#!/usr/bin/env python3
"""Single frozen W1 AST scoring pass for L5 II-B v6 (GraphQL, metadata only).

Generic frozen B_diff_regex (zero dataset-specific tokens).
Reads frozen `data/oss_commit_pairs_blind_v6.json`, verifies `FREEZE-SPEC.json`,
fetches non-test `.py` files and descriptive check status in memory via read-only
`gh api graphql` (falling back gracefully to `other` if unavailable), runs repaired
`ast_risk_extractor_v6.extract_python_ast_risk(..., removed_guard_hint=False)`,
and writes `data/oss_commit_metadata_v6.json` with ZERO third-party source committed.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import ast_risk_extractor_v6 as ast_ext  # noqa: E402

BLIND_PATH = HERE / "data/oss_commit_pairs_blind_v6.json"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
OUT_META_PATH = HERE / "data/oss_commit_metadata_v6.json"

# Strictly generic security-sink regex frozen BEFORE inspecting any v6 AST/diff scores.
DIFF_REGEX_RE = re.compile(
    r"^\+.*(\beval\s*\(|\bexec\s*\(|\bpickle\.|\byaml\.load\b|\bsubprocess\.|"
    r"\bos\.system\b|\btempfile\.mktemp\b|\bmd5\s*\(|\bsha1\s*\(|"
    r"\b__import__\s*\(|\bshell\s*=\s*True)",
    re.MULTILINE,
)

STATUS_QUERY = """
query($owner: String!, $name: String!, $oid: GitObjectID!) {
  repository(owner: $owner, name: $name) {
    object(oid: $oid) {
      ... on Commit {
        statusCheckRollup { state }
      }
    }
  }
}
"""

BLOB_QUERY = """
query($owner: String!, $name: String!, $expr: String!) {
  repository(owner: $owner, name: $name) {
    object(expression: $expr) {
      ... on Blob { text }
    }
  }
}
"""


def _sha256(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def verify_freeze() -> None:
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    for rel, expected in spec["files_sha256"].items():
        p = HERE / rel
        if not p.is_file():
            p = HERE / "data" / rel
        if not p.is_file():
            raise SystemExit(f"FREEZE missing: {rel}")
        actual = _sha256(p)
        if actual != expected:
            raise SystemExit(f"FREEZE SHA-256 mismatch on {rel}: {actual} != {expected}")


def gql_json(query: str, **fields: str) -> Any | None:
    cmd = ["gh", "api", "graphql", "-f", f"query={query}"]
    for k, v in fields.items():
        cmd += ["-f", f"{k}={v}"]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        return None
    try:
        return json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None


def get_ci_status(repo: str, sha: str) -> str:
    owner, name = repo.split("/", 1)
    d = gql_json(STATUS_QUERY, owner=owner, name=name, oid=sha)
    obj = (((d or {}).get("data") or {}).get("repository") or {}).get("object") or {}
    rollup = obj.get("statusCheckRollup")
    if not isinstance(rollup, dict):
        return "other"
    st = str(rollup.get("state") or "").upper()
    if st == "SUCCESS":
        return "green"
    if st in ("FAILURE", "ERROR"):
        return "red"
    return "other"


def score_commit(repo: str, rec: dict[str, Any]) -> dict[str, Any]:
    owner, name = repo.split("/", 1)
    sha = rec["sha"]
    py_files = list(rec.get("py_files", []))[:30]

    cats: set[str] = set()
    files_parsed = 0
    parse_failures = 0
    b_diff_flag = False

    # Batch blobs in chunks of 10 using GraphQL aliases (fast & quota-friendly)
    for start in range(0, len(py_files), 10):
        batch = py_files[start : start + 10]
        parts = []
        for idx, fn in enumerate(batch):
            expr = f"{sha}:{fn}".replace("\\", "\\\\").replace('"', '\\"')
            parts.append(f'f{idx}: object(expression: "{expr}") {{ ... on Blob {{ text }} }}')
        q = f'query {{ repository(owner: "{owner}", name: "{name}") {{ ' + " ".join(parts) + " } }"
        res = gql_json(q)
        rep = ((res or {}).get("data") or {}).get("repository") or {}
        for idx, fn in enumerate(batch):
            node = rep.get(f"f{idx}")
            if not isinstance(node, dict) or node.get("text") is None:
                continue
            src = node["text"]
            # Check generic regex against added/present lines (frozen generic baseline)
            pseudo_patch = "\n".join("+" + ln for ln in src.splitlines())
            if DIFF_REGEX_RE.search(pseudo_patch):
                b_diff_flag = True
            parsed = ast_ext.extract_python_ast_risk(src, removed_guard_hint=False)
            if parsed["parse_ok"]:
                files_parsed += 1
                cats.update(parsed["risk_categories"])
            else:
                parse_failures += 1

    sorted_cats = sorted(cats)
    out = dict(rec)
    out["ci_status"] = get_ci_status(repo, sha)
    out["ast_extractor_version"] = "v6"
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
    verify_freeze()
    blind = json.loads(BLIND_PATH.read_text(encoding="utf-8"))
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
            f"ben={b_scored['risk_tier']}{b_scored['risk_categories']}(p={b_scored['ast_files_parsed']}) | "
            f"vuln={v_scored['risk_tier']}{v_scored['risk_categories']}(p={v_scored['ast_files_parsed']}) => {split_mark}",
            flush=True,
        )
        new_pair = dict(pair)
        new_pair["benign"] = b_scored
        new_pair["vuln_intro"] = v_scored
        scored_pairs.append(new_pair)

    meta = {
        "schema": "L5-OSS-COMMIT-SPLIT-V6-CORPUS",
        "pair_count": len(scored_pairs),
        "commit_count": len(scored_pairs) * 2,
        "pairs": scored_pairs,
        "rejected_candidates": blind.get("rejected_candidates", []),
    }
    OUT_META_PATH.write_text(json.dumps(meta, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_META_PATH}", flush=True)


if __name__ == "__main__":
    main()
