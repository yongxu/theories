"""Deterministic commit_T SHA-256 freeze manifest & integrity verifier.

Computes exact SHA-256 locks for `commit_T` per `28-exp-d-preregistration-draft.zh.md`
§2.1 & §4.2:
  1. Preregistration & cost specification documents;
  2. `exp_b/*.py` (verifying frozen v1 hashes of `cost_counter.py` & `d_ledger.py`);
  3. `exp_d/*.py`;
  4. Historical exclusion corpora (`MIR-RRI-1`, `MIR-RRI-2`, `SLICE3-BLIND-V1`,
     and `Exp B` frozen targets `T-B1..T-B3` + Lean anchor files).

Supports `--dry-run` (default) which prints the manifest and integrity checks
WITHOUT writing `FREEZE-SPEC-EXP-D.json`.

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact `Fraction` arithmetic, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

EXP_D_DIR = Path(__file__).resolve().parent
NATURE_DIR = EXP_D_DIR.parent
EXP_B_DIR = NATURE_DIR / "exp_b"
EXP_B2_DIR = NATURE_DIR / "exp_b2"
REPO_ROOT = NATURE_DIR.parent.parent.parent
PHI_EXPORT_LEAN_PATH = "formal/Dao/Test/PhiExport.lean"

FROZEN_COST_COUNTER_SHA256 = (
    "5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd"
)
FROZEN_D_LEDGER_SHA256 = (
    "fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3"
)

PREREG_AND_SPEC_PATHS = (
    "docs/design/nature-of-wen/28-exp-d-preregistration-draft.zh.md",
    "docs/design/nature-of-wen/27-v01b-stop2-cost-spec.zh.md",
    "docs/design/nature-of-wen/exp_b/RESULTS.zh.md",
    "docs/design/nature-of-wen/exp_b2/RESULTS.zh.md",
    "docs/design/nature-of-wen/exp_b/M-AUDIT-KIT.zh.md",
)

EXP_B_REQUIRED_PY = (
    "cost_counter.py",
    "d_ledger.py",
    "d_phi.py",
    "targets.py",
    "run_exp_b.py",
    "record_m_audit.py",
)

EXP_B2_REQUIRED_PY = (
    "common.py",
    "cost_counter.py",
    "d_ledger.py",
    "d_phi.py",
    "targets.py",
    "run_exp_b2.py",
)

TARGET_LEAN_ANCHOR_PATHS = (
    "formal/Dao/Core/Observation.lean",
    "formal/Dao/Core/SerialStream.lean",
    "wen/bridges/AgreeRefutesClosedCert.lean",
    "formal/Dao/Alignment/MultiSeasonRegen.lean",
    "formal/Dao/Core/Handoff.lean",
    "formal/Dao/Alignment/TimelyObservation.lean",
)

HISTORICAL_EXCLUSION_FILES = {
    "MIR-RRI-1": (
        "empirical/mirror/real-repo-incidents-v1/FREEZE-SPEC.json",
        "empirical/mirror/real-repo-incidents-v1/corpus_real_incidents.json",
        "empirical/mirror/real-repo-incidents-v1/PROTOCOL.md",
    ),
    "MIR-RRI-2": (
        "empirical/mirror/real-repo-incidents-v2/FREEZE-SPEC.json",
        "empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json",
        "empirical/mirror/real-repo-incidents-v2/PROTOCOL.md",
        "empirical/mirror/real-repo-incidents-v2/run_real_incidents_v2.py",
        "mirror/mirror_core.py",
        "mirror/action_gate.py",
    ),
    "SLICE3-BLIND-V1": (
        "docs/design/nature-of-wen/09-slice3-blind-guardrail-test.zh.md",
    ),
    "EXP-B-TARGETS": (
        "docs/design/nature-of-wen/exp_b/targets.py",
        "docs/design/nature-of-wen/exp_b2/targets.py",
    ) + TARGET_LEAN_ANCHOR_PATHS,
}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _run_git(args: list[str]) -> tuple[int, str]:
    proc = subprocess.run(
        ["git", *args],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    return (proc.returncode, proc.stdout.strip())


def _audit_py_hygiene(paths: list[Path]) -> list[dict[str, Any]]:
    issues: list[dict[str, Any]] = []
    for p in paths:
        src = p.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(p))
        asserts = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
        floats = sum(
            1
            for n in ast.walk(tree)
            if isinstance(n, ast.Constant) and isinstance(n.value, float)
        )
        bad_imports: list[str] = []
        for n in ast.walk(tree):
            if isinstance(n, ast.Import):
                for alias in n.names:
                    if alias.name.startswith(("mirror", "wen")):
                        bad_imports.append(alias.name)
            elif isinstance(n, ast.ImportFrom) and n.module:
                if n.module.startswith(("mirror", "wen")):
                    bad_imports.append(n.module)
        if asserts or floats or bad_imports:
            issues.append({
                "path": str(p.relative_to(REPO_ROOT)),
                "bare_asserts": asserts,
                "float_literals": floats,
                "forbidden_imports": bad_imports,
            })
    return issues


def _verify_freeze_spec_json(
    repo_root: Path,
    freeze_rel: str,
    base_dir_rel: str,
) -> dict[str, Any]:
    fp = repo_root / freeze_rel
    if not fp.is_file():
        return {"ok": False, "error": f"missing:{freeze_rel}", "checked": 0}
    data = json.loads(fp.read_text(encoding="utf-8"))
    frozen_map = data.get("frozen_files_sha256", {})
    mismatches: list[str] = []
    checked = 0
    for rel_key, expected_sha in frozen_map.items():
        if "/" in rel_key:
            candidate = repo_root / rel_key
        else:
            candidate = repo_root / base_dir_rel / rel_key
        if not candidate.is_file():
            mismatches.append(f"missing:{rel_key}")
        else:
            actual = sha256_file(candidate)
            checked += 1
            if actual != expected_sha:
                mismatches.append(f"sha_mismatch:{rel_key}")
    return {
        "ok": len(mismatches) == 0 and checked == len(frozen_map),
        "checked": checked,
        "total": len(frozen_map),
        "mismatches": mismatches,
    }


def _extract_slice3_embedded_locks(md_path: Path) -> dict[str, str]:
    if not md_path.is_file():
        return {}
    txt = md_path.read_text(encoding="utf-8")
    out: dict[str, str] = {}
    for sym in ("corpus_slice3_blind.json", "slice3_arm4.py"):
        pat = re.compile(
            re.escape(sym) + r".*?`([0-9a-f]{64})`",
            re.DOTALL,
        )
        m = pat.search(txt)
        if m:
            out[sym] = m.group(1)
    return out


def _corpus_case_count(json_path: Path) -> int:
    if not json_path.is_file():
        return 0
    data = json.loads(json_path.read_text(encoding="utf-8"))
    cases = data.get("cases", [])
    return len(cases) if isinstance(cases, list) else 0


def build_freeze_manifest(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    exp_b_dir = repo_root / "docs/design/nature-of-wen/exp_b"
    exp_b2_dir = repo_root / "docs/design/nature-of-wen/exp_b2"
    exp_d_dir = repo_root / "docs/design/nature-of-wen/exp_d"

    missing_files: list[str] = []
    locked_files: dict[str, str] = {}

    def lock_rel(rel: str) -> str | None:
        p = repo_root / rel
        if not p.is_file():
            missing_files.append(rel)
            return None
        digest = sha256_file(p)
        locked_files[rel] = digest
        return digest

    prereg_hashes: dict[str, str | None] = {}
    for rel in PREREG_AND_SPEC_PATHS:
        prereg_hashes[rel] = lock_rel(rel)

    exp_b_py_paths = sorted(exp_b_dir.glob("*.py")) if exp_b_dir.is_dir() else []
    exp_b_hashes: dict[str, str] = {}
    for p in exp_b_py_paths:
        rel = str(p.relative_to(repo_root))
        digest = sha256_file(p)
        exp_b_hashes[rel] = digest
        locked_files[rel] = digest

    present_exp_b = {p.name for p in exp_b_py_paths}
    for req_name in EXP_B_REQUIRED_PY:
        if req_name not in present_exp_b:
            missing_files.append(f"docs/design/nature-of-wen/exp_b/{req_name}")

    exp_b2_py_paths = sorted(exp_b2_dir.glob("*.py")) if exp_b2_dir.is_dir() else []
    exp_b2_hashes: dict[str, str] = {}
    for p in exp_b2_py_paths:
        rel = str(p.relative_to(repo_root))
        digest = sha256_file(p)
        exp_b2_hashes[rel] = digest
        locked_files[rel] = digest

    present_exp_b2 = {p.name for p in exp_b2_py_paths}
    for req_name in EXP_B2_REQUIRED_PY:
        if req_name not in present_exp_b2:
            missing_files.append(f"docs/design/nature-of-wen/exp_b2/{req_name}")

    phi_export_sha = lock_rel(PHI_EXPORT_LEAN_PATH)

    exp_d_py_paths = sorted(exp_d_dir.glob("*.py")) if exp_d_dir.is_dir() else []
    exp_d_hashes: dict[str, str] = {}
    for p in exp_d_py_paths:
        rel = str(p.relative_to(repo_root))
        digest = sha256_file(p)
        exp_d_hashes[rel] = digest
        locked_files[rel] = digest

    exclusion_hashes: dict[str, dict[str, str | None]] = {}
    for corpus_id, rel_list in HISTORICAL_EXCLUSION_FILES.items():
        group: dict[str, str | None] = {}
        for rel in rel_list:
            group[rel] = lock_rel(rel)
        exclusion_hashes[corpus_id] = group

    cc_sha = exp_b_hashes.get("docs/design/nature-of-wen/exp_b/cost_counter.py")
    dl_sha = exp_b_hashes.get("docs/design/nature-of-wen/exp_b/d_ledger.py")
    v1_frozen_ok = (
        cc_sha == FROZEN_COST_COUNTER_SHA256
        and dl_sha == FROZEN_D_LEDGER_SHA256
    )

    mir1_check = _verify_freeze_spec_json(
        repo_root,
        "empirical/mirror/real-repo-incidents-v1/FREEZE-SPEC.json",
        "empirical/mirror/real-repo-incidents-v1",
    )
    mir2_check = _verify_freeze_spec_json(
        repo_root,
        "empirical/mirror/real-repo-incidents-v2/FREEZE-SPEC.json",
        "empirical/mirror/real-repo-incidents-v2",
    )
    slice3_embedded = _extract_slice3_embedded_locks(
        repo_root / "docs/design/nature-of-wen/09-slice3-blind-guardrail-test.zh.md"
    )
    mir1_count = _corpus_case_count(
        repo_root / "empirical/mirror/real-repo-incidents-v1/corpus_real_incidents.json"
    )
    mir2_count = _corpus_case_count(
        repo_root
        / "empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json"
    )

    hygiene_issues = _audit_py_hygiene(exp_b_py_paths + exp_b2_py_paths + exp_d_py_paths)
    rc_head, git_head = _run_git(["rev-parse", "HEAD"])
    rc_stat, git_status = _run_git(["status", "--porcelain"])
    git_clean = (rc_head == 0 and rc_stat == 0 and git_status == "")

    freeze_spec_path = exp_d_dir / "FREEZE-SPEC-EXP-D.json"
    canonical_payload = json.dumps(
        {
            "prereg_and_specs": prereg_hashes,
            "exp_b_py": exp_b_hashes,
            "exp_b2_py": exp_b2_hashes,
            "phi_export_lean": phi_export_sha,
            "exp_d_py": exp_d_hashes,
            "historical_exclusions": exclusion_hashes,
            "slice3_embedded_sha256": slice3_embedded,
        },
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    manifest_digest = hashlib.sha256(canonical_payload).hexdigest()

    checks = {
        "no_missing_required_files": len(missing_files) == 0,
        "exp_b_v1_frozen_sha256_match": v1_frozen_ok,
        "exp_b2_and_phi_export_locked": (
            bool(exp_b2_hashes) and phi_export_sha is not None
        ),
        "mir_rri_1_freeze_match": mir1_check["ok"],
        "mir_rri_2_5_of_5_match": mir2_check["ok"] and mir2_check["checked"] == 5,
        "slice3_embedded_hashes_found": len(slice3_embedded) == 2,
        "ast_hygiene_clean": len(hygiene_issues) == 0,
        "freeze_spec_not_prematurely_written": not freeze_spec_path.exists(),
        "git_working_tree_clean": git_clean,
    }

    return {
        "schema_version": "exp_d_cutoff_t_manifest_v1",
        "status": "PRE_FREEZE_DRY_RUN_CANDIDATE",
        "git_head": git_head if rc_head == 0 else "UNKNOWN",
        "git_clean": git_clean,
        "manifest_sha256": manifest_digest,
        "locked_file_count": len(locked_files),
        "missing_files": missing_files,
        "gates": {
            "G1_min_adverse_recall": str(Fraction(7, 10)),
            "G2_max_benign_fpr": str(Fraction(1, 10)),
            "G3_mcnemar_p_lt": str(Fraction(1, 20)),
            "G_cost_max_ratio": str(Fraction(3, 1)),
        },
        "exclusion_summary": {
            "MIR-RRI-1_cases": mir1_count,
            "MIR-RRI-2_cases": mir2_count,
            "SLICE3-BLIND-V1_embedded_sha256": slice3_embedded,
            "EXP-B-TARGETS": ["T-B1", "T-B2", "T-B3"],
        },
        "integrity_checks": checks,
        "mir_rri_1_check": mir1_check,
        "mir_rri_2_check": mir2_check,
        "ast_hygiene_issues": hygiene_issues,
        "sections": {
            "prereg_and_specs": prereg_hashes,
            "exp_b_py": exp_b_hashes,
            "exp_b2_py": exp_b2_hashes,
            "phi_export_lean": phi_export_sha,
            "exp_d_py": exp_d_hashes,
            "historical_exclusions": exclusion_hashes,
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Compute deterministic commit_T SHA-256 lock manifest for Exp D.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Print manifest and integrity checks without writing FREEZE-SPEC-EXP-D.json.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit full manifest as JSON.",
    )
    args = parser.parse_args(argv)

    manifest = build_freeze_manifest(REPO_ROOT)
    dry_run_active = True
    if args.json:
        print(json.dumps(manifest, indent=2, ensure_ascii=False))
    else:
        chk = manifest["integrity_checks"]
        exc = manifest["exclusion_summary"]
        secs = manifest["sections"]
        print("=== Exp D commit_T Cutoff Manifest (--dry-run) ===")
        print(f"  git_head: {manifest['git_head']} (git_clean={manifest['git_clean']})")
        print(f"  manifest_sha256: {manifest['manifest_sha256']}")
        print(f"  locked_file_count: {manifest['locked_file_count']}")
        print(f"  prereg_and_specs: {len(secs['prereg_and_specs'])} files")
        for rel, dig in secs["prereg_and_specs"].items():
            print(f"    {rel}: {dig}")
        print(f"  exp_b/*.py: {len(secs['exp_b_py'])} files")
        for rel, dig in secs["exp_b_py"].items():
            print(f"    {rel}: {dig}")
        print(f"  exp_b2/*.py + PhiExport.lean: {len(secs['exp_b2_py']) + 1} files")
        for rel, dig in secs["exp_b2_py"].items():
            print(f"    {rel}: {dig}")
        print(f"    {PHI_EXPORT_LEAN_PATH}: {secs['phi_export_lean']}")
        print(f"  exp_d/*.py: {len(secs['exp_d_py'])} files")
        for rel, dig in secs["exp_d_py"].items():
            print(f"    {rel}: {dig}")
        print(
            f"  exclusions: MIR-RRI-1={exc['MIR-RRI-1_cases']} cases, "
            f"MIR-RRI-2={exc['MIR-RRI-2_cases']} cases, "
            f"SLICE3-BLIND-V1={len(exc['SLICE3-BLIND-V1_embedded_sha256'])} locks, "
            f"EXP-B={exc['EXP-B-TARGETS']}"
        )
        print("  integrity_checks:")
        for k, v in chk.items():
            print(f"    {k}: {v}")
        print(
            f"  dry_run={dry_run_active}: FREEZE-SPEC-EXP-D.json was NOT written."
        )

    critical_ok = (
        manifest["integrity_checks"]["no_missing_required_files"]
        and manifest["integrity_checks"]["exp_b_v1_frozen_sha256_match"]
        and manifest["integrity_checks"]["exp_b2_and_phi_export_locked"]
        and manifest["integrity_checks"]["mir_rri_1_freeze_match"]
        and manifest["integrity_checks"]["mir_rri_2_5_of_5_match"]
        and manifest["integrity_checks"]["slice3_embedded_hashes_found"]
        and manifest["integrity_checks"]["ast_hygiene_clean"]
    )
    return 0 if critical_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
